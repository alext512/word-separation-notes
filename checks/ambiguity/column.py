"""Build binary blocks from the column-sum argument and check all cut pairs.

Uses standard Python 3.11. Default sizes 14 and 15. Memory proportional to
the block length plus O(2**q) tree nodes, time also quadratic in cut count
for the explicit splice test. No files are generated.
"""
from collections import deque
from hashlib import sha256
from sys import argv


class Table:
    def __init__(self, q):
        self.q = q
        self.all = (1 << q) - 1
        # Matrix rows of letter one on the first eleven positions.
        rows = [{6}, {7}, set(), {3}, {2, 4}, {3}, {0}, {1}, {9}, {10}, {8}]
        self.action = []
        for mat in [rows, [{i for i in range(11) if j in rows[i]} for j in range(11)]]:
            masks = [sum(1 << j for j in row) for row in mat]
            lut = [0]
            for mask in masks:
                lut += [x | mask for x in lut]
            self.action.append(lut)

    def step(self, x, digit, back=False):
        if digit == 49:
            return (x & ~2047) | self.action[back][x & 2047]
        assert digit == 48
        if back:
            return (x >> 1) | ((x & 1) << (self.q - 1))
        return ((x << 1) & self.all) | (x >> (self.q - 1))

    def apply(self, x, word, back=False):
        # In backward mode pass the word in its actual reading order.
        for digit in word:
            x = self.step(x, digit, back)
        return x

    def turn(self, offset, back=False):
        return b'0' * ((-offset if back else offset) % self.q)

    def local(self, j, back=False):
        return self.turn(2-j, back) + b'111111' + self.turn(j-2, back)

    def goto(self, start, target, back=False):
        """Guard-preserving paths to/from every state of one weight via a hub."""
        if start == target:
            return b''
        weight = start.bit_count()
        assert target.bit_count() == weight
        key = (back, weight)
        if key not in self.trees:
            guard = 42 if back else 21
            hub = guard | (((1 << (weight-3))-1) << 6)
            queue = deque([hub])
            tree = {hub: None}
            while queue:
                x = queue.popleft()
                moves = [(self.turn(1, back), self.turn(-1, back)),
                         (self.turn(-1, back), self.turn(1, back))]
                if (x & 63) == guard:
                    moves.extend([(b'111', b'111'), (b'1111', b'11'), (b'11', b'1111')])
                for step, undo in moves:
                    y = self.apply(x, step, back)
                    if y in tree:
                        continue
                    assert self.apply(y, undo, back) == x
                    tree[y] = x, step, undo
                    queue.append(y)
            self.trees[key] = tree
        tree = self.trees[key]
        up, down = [], []
        while tree[start]:
            start, _, undo = tree[start]
            up.append(undo)
        while tree[target]:
            target, step, _ = tree[target]
            down.append(step)
        assert start == target
        return b''.join(up + down[::-1])

    def grow(self, index, target, back=False):
        source = 1 if back else 4
        word = self.turn(source-index, back)
        for j in ((0, 2) if back else (2, 0)):
            word += self.local(j, back)
        x = self.apply(1 << index, word, back)
        assert x == (42 if back else 21)
        while x.bit_count() < target.bit_count():
            # Need 0010 or its transpose counterpart 0100 in sites 6..9.
            # At the first step use the buffer as a source to grow one extra bit.
            if x.bit_count() == 3:
                j = 4 if back else self.q - 2
                segment = self.local(j, back)
            else:
                y = (42 if back else 21) | (1 << (7 if back else 8))
                y |= ((1 << (x.bit_count()-4))-1) << 10
                segment = self.goto(x, y, back) + self.local(6, back)
            word += segment
            new = self.apply(x, segment, back)
            assert new.bit_count() == x.bit_count()+1, (x, new, back)
            x = new
        word += self.goto(x, target, back)
        assert self.apply(1 << index, word, back) == target
        return word

    def build(self):
        q = self.q
        self.trees = {}
        # Build the final singleton filter and find an input that survives it.
        filt = b''.join(self.local(i) for parity in [0, 1]
                        for i in reversed(range(parity, q-3, 2))) + self.local(2)
        assert self.apply(self.all, filt) == 1
        y = next(i for i in range(q) if self.apply(1 << i, filt))
        endpoint = self.all ^ sum(1 << i for i in range(3, 14, 2))
        tail = self.grow(y, endpoint, True)[::-1] + filt + self.turn(11)
        for i in range(q):
            if (endpoint >> i) & 1:
                assert self.apply(1 << i, tail) == (1 << 11)
        # Visit all vectors, one weight at a time.
        x = 21 | (((1 << (q-9)) - 1) << 6)
        word = bytearray(self.grow(11, x))
        cuts = {}
        for w in range(q-6, 5, -1):
            guarded = set()
            for data in range(1 << (q-6)):
                if data.bit_count() != w-3:
                    continue
                z = 21 | (data << 6)
                for _ in range(q):
                    guarded.add(z)
                    z = self.step(z, 48)
            for z in sorted(guarded):
                word += self.goto(x, z)
                x = z
                cuts[len(word)] = z
            assert len(self.trees[False, w]) == len(guarded)
            if w > 6:
                z = 21 | 64 | (((1 << (w-4))-1) << 10)
                word += self.goto(x, z)
                word += self.local(6)
                x = z ^ 64
        word += self.goto(x, sum(1 << i for i in range(0, 12, 2)))
        for j in reversed(range(0, 12, 2)):
            word += self.local(j)
        word += tail
        return bytes(word), cuts


def check(q):
    tab = Table(q)
    for i in range(6, q):
        x = 21 | (1 << i)
        j = {8: 9, 9: 10, 10: 8}.get(i, i)
        assert tab.apply(x, b'1111') == 21 | (1 << j)
        assert tab.apply(x, b'111'+tab.turn(-2)) == 21 | (1 << (6+(i-8) % (q-6)))
    word, cuts = tab.build()
    root = 1 << 11
    x = root
    residues = {}
    ones = 0
    padded = None
    for pos, digit in enumerate(word):
        if pos in cuts:
            assert cuts[pos] == x
            key = (pos-ones) % q
            if key in residues and padded is None:
                low, earlier = residues[key]
                extra = ones - earlier
                padded = b'0' * (pos-low-extra) + b'1' * extra + word[:low] + word[pos:]
            residues[key] = pos, ones
        x = tab.step(x, digit)
        ones += (digit == 49)
    assert x == 0
    assert padded and len(padded) == len(word) and padded.count(49) == word.count(49)
    assert tab.apply(root, padded) == root
    # Backward acceptance masks at cuts. The forward trace and these masks
    # give an exact decision on every shortcut without rebuilding the words.
    y = root
    masks = []
    for pos in reversed(range(len(word))):
        y = tab.step(y, word[pos], True)
        if pos in cuts:
            assert y == tab.all ^ cuts[pos]
            masks.append(y)
    assert len(set(masks)) == len(cuts)
    for i, mask in enumerate(masks):
        for later in masks[:i]:
            assert (tab.all ^ mask) & later
    print(f"q={q} cuts={len(cuts)} pairs={len(cuts)*(len(cuts)-1)//2} "
          f"bits={len(word)} sha256={sha256(word).hexdigest()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for size in map(int, argv[1:] or [14, 15]):
        check(size)
