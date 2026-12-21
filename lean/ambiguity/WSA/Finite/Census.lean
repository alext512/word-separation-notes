import WSA.Finite.Parts

/-! Three-site certificate sets. The numbers proposed by tools/certificates.py
are individually checked by kernel reduction, followed by both counts. -/
namespace WSA
open scoped Classical
noncomputable section
namespace FiniteTable
open FiniteRelation

set_option maxHeartbeats 1500000 in
theorem whole_0_0 : line8 wholeCode (true,true,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_1 : line8 wholeCode (true,true,true) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_2 : line8 wholeCode (true,true,true) (true,false,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_3 : line8 wholeCode (true,true,true) (true,false,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_4 : line8 wholeCode (true,true,true) (false,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_5 : line8 wholeCode (true,true,true) (false,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_6 : line8 wholeCode (true,true,true) (false,false,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0_7 : line8 wholeCode (true,true,true) (false,false,false) =
    [1] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_0 : chunk wholeCode (true,true,true) =
    [1] := by
  simp only [split8,unroll,whole_0_0,whole_0_1,whole_0_2,whole_0_3,whole_0_4,whole_0_5,whole_0_6,whole_0_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_1_0 : line8 wholeCode (true,true,false) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_1 : line8 wholeCode (true,true,false) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_2 : line8 wholeCode (true,true,false) (true,false,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_3 : line8 wholeCode (true,true,false) (true,false,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_4 : line8 wholeCode (true,true,false) (false,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_5 : line8 wholeCode (true,true,false) (false,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_6 : line8 wholeCode (true,true,false) (false,false,true) =
    [1] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1_7 : line8 wholeCode (true,true,false) (false,false,false) =
    [12,12,4,12,13,15] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_1 : chunk wholeCode (true,true,false) =
    [1,12,12,4,12,13,15] := by
  simp only [split8,unroll,whole_1_0,whole_1_1,whole_1_2,whole_1_3,whole_1_4,whole_1_5,whole_1_6,whole_1_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_2_0 : line8 wholeCode (true,false,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_1 : line8 wholeCode (true,false,true) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_2 : line8 wholeCode (true,false,true) (true,false,true) =
    [48] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_3 : line8 wholeCode (true,false,true) (true,false,false) =
    [48] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_4 : line8 wholeCode (true,false,true) (false,true,true) =
    [16] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_5 : line8 wholeCode (true,false,true) (false,true,false) =
    [49] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_6 : line8 wholeCode (true,false,true) (false,false,true) =
    [48] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2_7 : line8 wholeCode (true,false,true) (false,false,false) =
    [1,51] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_2 : chunk wholeCode (true,false,true) =
    [48,48,16,49,48,1,51] := by
  simp only [split8,unroll,whole_2_0,whole_2_1,whole_2_2,whole_2_3,whole_2_4,whole_2_5,whole_2_6,whole_2_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_3_0 : line8 wholeCode (true,false,false) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_1 : line8 wholeCode (true,false,false) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_2 : line8 wholeCode (true,false,false) (true,false,true) =
    [32,48] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_3 : line8 wholeCode (true,false,false) (true,false,false) =
    [128,128,176,240] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_4 : line8 wholeCode (true,false,false) (false,true,true) =
    [81] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_5 : line8 wholeCode (true,false,false) (false,true,false) =
    [8,140,138,255,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_6 : line8 wholeCode (true,false,false) (false,false,true) =
    [128,195,162,243] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3_7 : line8 wholeCode (true,false,false) (false,false,false) =
    [12,204,69,207,255,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_3 : chunk wholeCode (true,false,false) =
    [32,48,128,128,176,240,81,8,
      140,138,255,255,128,195,162,243,
      12,204,69,207,255,255] := by
  simp only [split8,unroll,whole_3_0,whole_3_1,whole_3_2,whole_3_3,whole_3_4,whole_3_5,whole_3_6,whole_3_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_4_0 : line8 wholeCode (false,true,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_1 : line8 wholeCode (false,true,true) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_2 : line8 wholeCode (false,true,true) (true,false,true) =
    [16] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_3 : line8 wholeCode (false,true,true) (true,false,false) =
    [81] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_4 : line8 wholeCode (false,true,true) (false,true,true) =
    [80] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_5 : line8 wholeCode (false,true,true) (false,true,false) =
    [64,80] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_6 : line8 wholeCode (false,true,true) (false,false,true) =
    [64,80] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4_7 : line8 wholeCode (false,true,true) (false,false,false) =
    [4,69,68,68,68,85] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_4 : chunk wholeCode (false,true,true) =
    [16,81,80,64,80,64,80,4,
      69,68,68,68,85] := by
  simp only [split8,unroll,whole_4_0,whole_4_1,whole_4_2,whole_4_3,whole_4_4,whole_4_5,whole_4_6,whole_4_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_5_0 : line8 wholeCode (false,true,false) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_1 : line8 wholeCode (false,true,false) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_2 : line8 wholeCode (false,true,false) (true,false,true) =
    [49] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_3 : line8 wholeCode (false,true,false) (true,false,false) =
    [8,138,140,153,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_4 : line8 wholeCode (false,true,false) (false,true,true) =
    [80] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_5 : line8 wholeCode (false,true,false) (false,true,false) =
    [128,128,208,240] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_6 : line8 wholeCode (false,true,false) (false,false,true) =
    [129,196,128,245] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5_7 : line8 wholeCode (false,true,false) (false,false,false) =
    [12,1,207,68,204,221,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_5 : chunk wholeCode (false,true,false) =
    [49,8,138,140,153,255,80,128,
      128,208,240,129,196,128,245,12,
      1,207,68,204,221,255] := by
  simp only [split8,unroll,whole_5_0,whole_5_1,whole_5_2,whole_5_3,whole_5_4,whole_5_5,whole_5_6,whole_5_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_6_0 : line8 wholeCode (false,false,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_1 : line8 wholeCode (false,false,true) (true,true,false) =
    [1] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_2 : line8 wholeCode (false,false,true) (true,false,true) =
    [32,48] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_3 : line8 wholeCode (false,false,true) (true,false,false) =
    [162,129,128,243] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_4 : line8 wholeCode (false,false,true) (false,true,true) =
    [80] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_5 : line8 wholeCode (false,false,true) (false,true,false) =
    [165,128,196,245] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_6 : line8 wholeCode (false,false,true) (false,false,true) =
    [176,208,128,240] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6_7 : line8 wholeCode (false,false,true) (false,false,false) =
    [13,255,68,221,204,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_6 : chunk wholeCode (false,false,true) =
    [1,32,48,162,129,128,243,80,
      165,128,196,245,176,208,128,240,
      13,255,68,221,204,255] := by
  simp only [split8,unroll,whole_6_0,whole_6_1,whole_6_2,whole_6_3,whole_6_4,whole_6_5,whole_6_6,whole_6_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem whole_7_0 : line8 wholeCode (false,false,false) (true,true,true) =
    [1] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_1 : line8 wholeCode (false,false,false) (true,true,false) =
    [10,2,10,10,11,15] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_2 : line8 wholeCode (false,false,false) (true,false,true) =
    [2,34,34,35,34,51] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_3 : line8 wholeCode (false,false,false) (true,false,false) =
    [10,34,170,1,175,187,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_4 : line8 wholeCode (false,false,false) (false,true,true) =
    [1,85] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_5 : line8 wholeCode (false,false,false) (false,true,false) =
    [10,35,175,170,255,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_6 : line8 wholeCode (false,false,false) (false,false,true) =
    [11,34,187,255,170,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7_7 : line8 wholeCode (false,false,false) (false,false,false) =
    [1,15,51,255,85,255,255,255] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem whole_7 : chunk wholeCode (false,false,false) =
    [1,10,2,10,10,11,15,2,
      34,34,35,34,51,10,34,170,
      1,175,187,255,1,85,10,35,
      175,170,255,255,11,34,187,255,
      170,255,1,15,51,255,85,255,
      255,255] := by
  simp only [split8,unroll,whole_7_0,whole_7_1,whole_7_2,whole_7_3,whole_7_4,whole_7_5,whole_7_6,whole_7_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem whole_tested : (selected EU).card = 12502 := by
  simp only [whole_count,positive_coincidences (book wholeCode) (book wholeCode),chunks,unroll]
  simp only [whole_0,whole_1,whole_2,whole_3,whole_4,whole_5,whole_6,whole_7,List.cons_append,List.nil_append]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_0 : line8 compact (true,true,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_1 : line8 compact (true,true,true) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_2 : line8 compact (true,true,true) (true,false,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_3 : line8 compact (true,true,true) (true,false,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_4 : line8 compact (true,true,true) (false,true,true) =
    [1048576,1064960] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_5 : line8 compact (true,true,true) (false,true,false) =
    [2097152,2130944,3194880,3195904] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_6 : line8 compact (true,true,true) (false,false,true) =
    [49152,1081600,1097984] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0_7 : line8 compact (true,true,true) (false,false,false) =
    [2113536,2147328,3195136,3196161] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_0 : chunk compact (true,true,true) =
    [1048576,1064960,2097152,2130944,3194880,3195904,49152,1081600,
      1097984,2113536,2147328,3195136,3196161] := by
  simp only [split8,unroll,inside_0_0,inside_0_1,inside_0_2,inside_0_3,inside_0_4,inside_0_5,inside_0_6,inside_0_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_1_0 : line8 compact (true,true,false) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_1 : line8 compact (true,true,false) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_2 : line8 compact (true,true,false) (true,false,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_3 : line8 compact (true,true,false) (true,false,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_4 : line8 compact (true,true,false) (false,true,true) =
    [1048576,1064960] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_5 : line8 compact (true,true,false) (false,true,false) =
    [8388608,8390656,8388608,8390656,10488832,10521600,11586560,11586560] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_6 : line8 compact (true,true,false) (false,false,true) =
    [49152,1081600,1097985] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1_7 : line8 compact (true,true,false) (false,false,false) =
    [8650752,8652812,8650752,8652812,10767364,10800140,11848973,11848975] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_1 : chunk compact (true,true,false) =
    [1048576,1064960,8388608,8390656,8388608,8390656,10488832,10521600,
      11586560,11586560,49152,1081600,1097985,8650752,8652812,8650752,
      8652812,10767364,10800140,11848973,11848975] := by
  simp only [split8,unroll,inside_1_0,inside_1_1,inside_1_2,inside_1_3,inside_1_4,inside_1_5,inside_1_6,inside_1_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_2_0 : line8 compact (true,false,true) (true,true,true) =
    [4194304,4259840] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_1 : line8 compact (true,false,true) (true,true,false) =
    [4194304,4259840] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_2 : line8 compact (true,false,true) (true,false,true) =
    [4194816,4260400] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_3 : line8 compact (true,false,true) (true,false,false) =
    [4194816,4260400] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_4 : line8 compact (true,false,true) (false,true,true) =
    [5243648,5325584] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_5 : line8 compact (true,false,true) (false,true,false) =
    [2097152,2130944,7389952,7456561] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_6 : line8 compact (true,false,true) (false,false,true) =
    [49152,5276416,5358384] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2_7 : line8 compact (true,false,true) (false,false,false) =
    [2113536,2147329,7389952,7456563] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_2 : chunk compact (true,false,true) =
    [4194304,4259840,4194304,4259840,4194816,4260400,4194816,4260400,
      5243648,5325584,2097152,2130944,7389952,7456561,49152,5276416,
      5358384,2113536,2147329,7389952,7456563] := by
  simp only [split8,unroll,inside_2_0,inside_2_1,inside_2_2,inside_2_3,inside_2_4,inside_2_5,inside_2_6,inside_2_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_3_0 : line8 compact (true,false,false) (true,true,true) =
    [16777216,16912384,21168128,21172224] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_1 : line8 compact (true,false,false) (true,true,false) =
    [33554432,33562624,50343936,50475008,33554432,33562624,54734848,54734848] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_2 : line8 compact (true,false,false) (true,false,true) =
    [12288,16785408,16920576,12288,21176864,21180976] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_3 : line8 compact (true,false,false) (true,false,false) =
    [34082816,34091008,50868224,50999424,34082816,34091136,55259824,55259888] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_4 : line8 compact (true,false,false) (false,true,true) =
    [16777216,16912384,22217472,22238033] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_5 : line8 compact (true,false,false) (false,true,false) =
    [42729472,42739720,59518976,59652236,44829696,44870794,67108863,67108863] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_6 : line8 compact (true,false,false) (false,false,true) =
    [12288,16785408,16920704,61635,22258594,22279155] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3_7 : line8 compact (true,false,false) (false,false,false) =
    [42733568,42743820,59518976,59652300,44850245,44891343,67108863,67108863] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_3 : chunk compact (true,false,false) =
    [16777216,16912384,21168128,21172224,33554432,33562624,50343936,50475008,
      33554432,33562624,54734848,54734848,12288,16785408,16920576,12288,
      21176864,21180976,34082816,34091008,50868224,50999424,34082816,34091136,
      55259824,55259888,16777216,16912384,22217472,22238033,42729472,42739720,
      59518976,59652236,44829696,44870794,67108863,67108863,12288,16785408,
      16920704,61635,22258594,22279155,42733568,42743820,59518976,59652300,
      44850245,44891343,67108863,67108863] := by
  simp only [split8,unroll,inside_3_0,inside_3_1,inside_3_2,inside_3_3,inside_3_4,inside_3_5,inside_3_6,inside_3_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_4_0 : line8 compact (false,true,true) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_1 : line8 compact (false,true,true) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_2 : line8 compact (false,true,true) (true,false,true) =
    [768,784] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_3 : line8 compact (false,true,true) (true,false,false) =
    [768,849] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_4 : line8 compact (false,true,true) (false,true,true) =
    [1049088,1065552] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_5 : line8 compact (false,true,true) (false,true,false) =
    [3072,3072,2099200,2132992,3197504,3198544] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_6 : line8 compact (false,true,true) (false,false,true) =
    [49216,1082112,1098576] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4_7 : line8 compact (false,true,true) (false,false,false) =
    [3076,3141,2115652,2149444,3197764,3198805] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_4 : chunk compact (false,true,true) =
    [768,784,768,849,1049088,1065552,3072,3072,
      2099200,2132992,3197504,3198544,49216,1082112,1098576,3076,
      3141,2115652,2149444,3197764,3198805] := by
  simp only [split8,unroll,inside_4_0,inside_4_1,inside_4_2,inside_4_3,inside_4_4,inside_4_5,inside_4_6,inside_4_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_5_0 : line8 compact (false,true,false) (true,true,true) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_1 : line8 compact (false,true,false) (true,true,false) =
    [] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_2 : line8 compact (false,true,false) (true,false,true) =
    [768,817] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_3 : line8 compact (false,true,false) (true,false,false) =
    [786432,786440,786432,786570,786432,786572,787353,787455] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_4 : line8 compact (false,true,false) (false,true,true) =
    [1049088,1065552] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_5 : line8 compact (false,true,false) (false,true,false) =
    [8913920,8915968,8913920,8916096,11013120,11046016,12111568,12111600] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_6 : line8 compact (false,true,false) (false,false,true) =
    [129,49348,1082240,1098741] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5_7 : line8 compact (false,true,false) (false,false,false) =
    [9176064,9178124,9176065,9178319,11291716,11324620,12373981,12374015] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_5 : chunk compact (false,true,false) =
    [768,817,786432,786440,786432,786570,786432,786572,
      787353,787455,1049088,1065552,8913920,8915968,8913920,8916096,
      11013120,11046016,12111568,12111600,129,49348,1082240,1098741,
      9176064,9178124,9176065,9178319,11291716,11324620,12373981,12374015] := by
  simp only [split8,unroll,inside_5_0,inside_5_1,inside_5_2,inside_5_3,inside_5_4,inside_5_5,inside_5_6,inside_5_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_6_0 : line8 compact (false,false,true) (true,true,true) =
    [196608,4325632,4391168] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_1 : line8 compact (false,false,true) (true,true,false) =
    [196608,4325632,4391169] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_2 : line8 compact (false,false,true) (true,false,true) =
    [196640,4326144,4391728] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_3 : line8 compact (false,false,true) (true,false,false) =
    [196770,129,4326272,4391923] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_4 : line8 compact (false,false,true) (false,true,true) =
    [196608,5374720,5456720] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_5 : line8 compact (false,false,true) (false,true,false) =
    [3072,199845,2099200,2133120,7523268,7589877] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_6 : line8 compact (false,false,true) (false,false,true) =
    [196784,49360,5407616,5489648] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6_7 : line8 compact (false,false,true) (false,false,false) =
    [3085,199935,2115652,2149597,7523276,7589887] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_6 : chunk compact (false,false,true) =
    [196608,4325632,4391168,196608,4325632,4391169,196640,4326144,
      4391728,196770,129,4326272,4391923,196608,5374720,5456720,
      3072,199845,2099200,2133120,7523268,7589877,196784,49360,
      5407616,5489648,3085,199935,2115652,2149597,7523276,7589887] := by
  simp only [split8,unroll,inside_6_0,inside_6_1,inside_6_2,inside_6_3,inside_6_4,inside_6_5,inside_6_6,inside_6_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 1500000 in
theorem inside_7_0 : line8 compact (false,false,false) (true,true,true) =
    [16842752,16977920,21168384,21172481] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_1 : line8 compact (false,false,false) (true,true,false) =
    [33816576,33824778,50671618,50802698,33816576,33824778,54997259,54997263] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_2 : line8 compact (false,false,false) (true,false,true) =
    [12290,16850978,16986146,12323,21177122,21181235] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_3 : line8 compact (false,false,false) (true,false,false) =
    [34344960,34353162,51195938,51327146,34344961,34353327,55522235,55522303] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_4 : line8 compact (false,false,false) (false,true,true) =
    [16842752,16977921,22217472,22238037] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_5 : line8 compact (false,false,false) (false,true,false) =
    [42730496,42740746,59585571,59718831,44829696,44870826,67108863,67108863] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_6 : line8 compact (false,false,false) (false,false,true) =
    [12299,16850978,16986299,61695,22258602,22279167] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7_7 : line8 compact (false,false,false) (false,false,false) =
    [42734593,42744847,59585587,59718911,44850261,44891391,67108863,67108863] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem inside_7 : chunk compact (false,false,false) =
    [16842752,16977920,21168384,21172481,33816576,33824778,50671618,50802698,
      33816576,33824778,54997259,54997263,12290,16850978,16986146,12323,
      21177122,21181235,34344960,34353162,51195938,51327146,34344961,34353327,
      55522235,55522303,16842752,16977921,22217472,22238037,42730496,42740746,
      59585571,59718831,44829696,44870826,67108863,67108863,12299,16850978,
      16986299,61695,22258602,22279167,42734593,42744847,59585587,59718911,
      44850261,44891391,67108863,67108863] := by
  simp only [split8,unroll,inside_7_0,inside_7_1,inside_7_2,inside_7_3,inside_7_4,inside_7_5,inside_7_6,inside_7_7,List.cons_append,List.nil_append]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem inside_tested : (selected Within).card = 33490 := by
  simp only [compact_count,positive_coincidences (book compact) (book compact),chunks,unroll]
  simp only [inside_0,inside_1,inside_2,inside_3,inside_4,inside_5,inside_6,inside_7,List.cons_append,List.nil_append]
  decide +kernel

end FiniteTable
end
end WSA
