module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01756, EN.Certificate.DegreeTransfer.P002.m0896), (EN.Certificate.SharedKeys.v07478, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10975, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11260, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11261, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10975, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11260, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11261, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11775, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11835, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11836, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11907, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-161971) 16777216, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04376, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16075, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16117, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19293, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19293, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19293, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20914, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21068, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17497, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17592, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21450, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21502, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (336185) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04375, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16097, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16117, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19760, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19760, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19760, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21041, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21068, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17553, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17592, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21477, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21502, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04374, EN.Certificate.DegreeTransfer.P006.m2154), (EN.Certificate.SharedKeys.v17080, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17197, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17352, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17418, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19225, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19293, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19760, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19225, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19293, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19760, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19844, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20893, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20914, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21041, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21068, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20236, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21187, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21187, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21416, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21450, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21477, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21502, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def row7 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-180303) 33554432, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04373, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17465, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17497, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17553, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17592, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20236, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20236, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21187, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20236, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20314, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20502, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20598, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21187, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21187, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21229, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21300, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21351, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21416, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21450, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21477, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21502, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (17061) 8388608, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01774, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04382, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04473, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07878, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08146, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08152, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08152, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11280, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11629, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11846, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11917, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-170279) 33554432, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01773, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04392, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04473, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07896, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08146, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08152, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11286, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08152, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11286, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11292, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11629, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11851, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11917, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (76153) 33554432, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01772, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07484, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07878, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07896, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08146, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10982, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11286, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10982, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11286, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11781, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11846, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11851, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11917, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-172475) 16777216, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01771, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07491, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v07903, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08152, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10982, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11286, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11623, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10988, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11280, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11292, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11629, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11781, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11846, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11851, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11917, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-172475) 16777216, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-568861) 33554432, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04382, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16076, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16118, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17419, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17420, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17420, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19296, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19847, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20916, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21070, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17499, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17595, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20316, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20600, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20318, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20318, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21233, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21355, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21451, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21503, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-151897) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04381, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16098, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16118, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17353, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17419, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17420, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19761, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17420, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19761, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19762, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19847, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21042, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21070, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17555, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17595, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20503, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20600, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20505, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20505, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21303, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21355, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21478, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21503, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223223) 33554432, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04380, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17081, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17353, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17419, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19226, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19761, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19226, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19761, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20894, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20916, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21042, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21070, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20237, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20316, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20503, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20600, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21188, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21188, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21417, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21451, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21478, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21503, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-291787) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04379, EN.Certificate.DegreeTransfer.P006.m2167), (EN.Certificate.SharedKeys.v17082, EN.Certificate.DegreeTransfer.P006.m2168), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17354, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17420, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19226, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19761, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19846, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19227, EN.Certificate.DegreeTransfer.P006.m2169), (EN.Certificate.SharedKeys.v19296, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19762, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19847, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20894, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20916, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21042, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21070, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20239, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20318, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20505, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21188, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21190, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21233, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21303, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21355, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21417, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21451, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21478, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21503, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-291787) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-43391) 8388608, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04378, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17467, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17499, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17555, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17595, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20237, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20316, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20503, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20600, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20239, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20318, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20505, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21188, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20239, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20318, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20505, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20602, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21188, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21231, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21301, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21353, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21190, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21233, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21303, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21355, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21417, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21451, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21478, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21503, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (521057) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04387, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16077, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16119, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20917, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21071, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17498, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17594, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21452, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21504, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-194851) 33554432, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04386, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16099, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16119, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19763, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19763, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19763, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21043, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21071, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17554, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17594, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21479, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21504, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04385, EN.Certificate.DegreeTransfer.P006.m2154), (EN.Certificate.SharedKeys.v17083, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17355, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17421, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19228, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19763, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19228, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19763, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19848, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20895, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20917, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21043, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21071, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20238, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21189, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21189, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21418, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21452, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21479, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21504, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-118843) 16777216, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04384, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17466, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17498, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17554, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17594, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20238, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20238, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21189, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20238, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20317, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20504, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20601, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21189, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21189, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21232, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21302, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21354, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21418, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21452, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21479, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21504, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1039313) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01769, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04393, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04472, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07897, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08145, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08151, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08151, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11293, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11628, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11852, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11916, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-997805) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01773, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04381, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04472, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07877, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08145, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08151, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11273, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08151, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11273, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11279, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11628, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11845, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11916, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-824289) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01768, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07483, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07877, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07897, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08145, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10981, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11273, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10981, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11273, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11780, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11845, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11852, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11916, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-641107) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01767, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07490, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07890, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08151, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10981, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11273, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11622, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10987, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11279, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11293, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11628, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11780, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11845, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11852, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11916, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-641107) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-81847) 8388608, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04393, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16078, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16120, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17202, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17422, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17423, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17423, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19299, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19851, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20918, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21073, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17500, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17597, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20319, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20604, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20320, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20320, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21235, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21358, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21455, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21508, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (188161) 33554432, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04392, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16098, EN.Certificate.DegreeTransfer.P006.m2170), (EN.Certificate.SharedKeys.v16120, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17356, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17422, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17423, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19765, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17423, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19765, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19766, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19851, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21045, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21073, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17555, EN.Certificate.DegreeTransfer.P006.m2171), (EN.Certificate.SharedKeys.v17597, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20507, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20604, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20508, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20508, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21306, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21358, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21483, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21508, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-113085) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04391, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17084, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17202, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17356, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17422, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19229, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19765, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19229, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19765, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20896, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20918, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21045, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21073, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20240, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20319, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20507, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20604, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21191, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21191, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21421, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21455, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21483, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21508, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-66471) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04390, EN.Certificate.DegreeTransfer.P006.m2167), (EN.Certificate.SharedKeys.v17085, EN.Certificate.DegreeTransfer.P006.m2168), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17358, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17423, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19229, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19765, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19850, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19230, EN.Certificate.DegreeTransfer.P006.m2169), (EN.Certificate.SharedKeys.v19299, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19766, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19851, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20896, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20918, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21045, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21073, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20241, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20320, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20508, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21191, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21192, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21235, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21306, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21358, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21421, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21455, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21483, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21508, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-66471) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1189807) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04389, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17468, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17500, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17555, EN.Certificate.DegreeTransfer.P006.m2171), (EN.Certificate.SharedKeys.v17597, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20240, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20319, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20507, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20604, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20241, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20320, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20508, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21191, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20241, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20320, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20508, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20605, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21191, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21234, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21305, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21357, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21192, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21235, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21306, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21358, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21421, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21455, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21483, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21508, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-624277) 67108864, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11400, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11863, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11927, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72315) 16777216, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01789, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04440, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04478, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11927, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (545597) 67108864, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01788, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07502, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07916, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08026, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08162, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11792, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11863, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11927, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (154991) 33554432, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01787, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07534, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11052, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11400, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11792, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11863, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11886, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11927, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (154991) 33554432, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1595145) 33554432, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20920, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21075, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17507, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21244, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21368, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21456, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21509, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2669325) 67108864, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04398, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16100, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16121, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21075, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21368, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21484, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21509, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (106317) 8388608, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04397, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17087, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17360, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20898, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20920, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21075, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20244, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21422, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21456, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21484, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21509, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-589) 2097152, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P006.m2167), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P006.m2168), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19241, EN.Certificate.DegreeTransfer.P006.m2169), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20898, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20920, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21047, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21075, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21244, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21368, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21422, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21456, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21484, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21509, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-589) 2097152, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-22377) 33554432, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04395, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17474, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17507, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20244, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21195, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21238, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21309, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21361, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21244, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21368, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21422, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21456, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21484, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21509, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (57103) 8388608, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11352, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11868, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11932, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (333217) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01805, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04446, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04483, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11932, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (516767) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01804, EN.Certificate.DegreeTransfer.P002.m0912), (EN.Certificate.SharedKeys.v07509, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08033, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11007, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11352, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11798, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11868, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11932, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (516767) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-184949) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01803, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07540, EN.Certificate.DegreeTransfer.P002.m0913), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11798, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11868, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11892, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11932, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1277089) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20921, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21076, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17508, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21239, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21362, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2174), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2175), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21457, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21510, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-334831) 8388608, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04404, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16101, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16122, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21076, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21362, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2175), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21485, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21510, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-253825) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04403, EN.Certificate.DegreeTransfer.P006.m2176), (EN.Certificate.SharedKeys.v17088, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17361, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20899, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20921, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21076, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21196, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21239, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21362, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2174), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2175), (EN.Certificate.SharedKeys.v21423, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21457, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21485, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21510, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-253825) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (23777) 4194304, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04402, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17094, EN.Certificate.DegreeTransfer.P006.m2177), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P006.m2169), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20899, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20921, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21048, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21076, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2174), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2175), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21423, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21457, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21485, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21510, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_255_4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (595089) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04401, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17475, EN.Certificate.DegreeTransfer.P006.m2163), (EN.Certificate.SharedKeys.v17508, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17563, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21196, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21239, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21310, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21362, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P006.m2165), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2174), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2175), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2172), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2173), (EN.Certificate.SharedKeys.v21423, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21457, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21485, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21510, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-949269) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P006.m2106), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P006.m2114), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20922, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21077, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17504, EN.Certificate.DegreeTransfer.P006.m2122), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P006.m2130), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21245, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21369, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21458, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21511, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3375861) 67108864, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04410, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v16102, EN.Certificate.DegreeTransfer.P006.m2138), (EN.Certificate.SharedKeys.v16123, EN.Certificate.DegreeTransfer.P006.m2107), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m2142), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P006.m2115), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21077, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v17558, EN.Certificate.DegreeTransfer.P006.m2146), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P006.m2123), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P006.m2150), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P006.m2131), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21369, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21486, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21511, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-62341) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04409, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v17089, EN.Certificate.DegreeTransfer.P006.m2155), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P006.m2108), (EN.Certificate.SharedKeys.v17362, EN.Certificate.DegreeTransfer.P006.m2139), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P006.m2109), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P006.m2157), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P006.m2116), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P006.m2143), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2117), (EN.Certificate.SharedKeys.v20900, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20922, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21077, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P006.m2159), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P006.m2124), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P006.m2147), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P006.m2125), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2161), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2132), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2151), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2133), (EN.Certificate.SharedKeys.v21424, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21458, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21486, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21511, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-409523) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04408, EN.Certificate.DegreeTransfer.P006.m2167), (EN.Certificate.SharedKeys.v17095, EN.Certificate.DegreeTransfer.P006.m2168), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P006.m2110), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m2140), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P006.m2111), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P006.m2156), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P006.m2112), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P006.m2141), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P006.m2113), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P006.m2169), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P006.m2118), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P006.m2144), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P006.m2119), (EN.Certificate.SharedKeys.v20900, EN.Certificate.DegreeTransfer.P006.m2158), (EN.Certificate.SharedKeys.v20922, EN.Certificate.DegreeTransfer.P006.m2120), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2145), (EN.Certificate.SharedKeys.v21077, EN.Certificate.DegreeTransfer.P006.m2121), (EN.Certificate.SharedKeys.v20252, EN.Certificate.DegreeTransfer.P006.m2164), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P006.m2126), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P006.m2148), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P006.m2127), (EN.Certificate.SharedKeys.v21197, EN.Certificate.DegreeTransfer.P006.m2160), (EN.Certificate.SharedKeys.v21240, EN.Certificate.DegreeTransfer.P006.m2128), (EN.Certificate.SharedKeys.v21311, EN.Certificate.DegreeTransfer.P006.m2149), (EN.Certificate.SharedKeys.v21363, EN.Certificate.DegreeTransfer.P006.m2129), (EN.Certificate.SharedKeys.v21206, EN.Certificate.DegreeTransfer.P006.m2166), (EN.Certificate.SharedKeys.v21245, EN.Certificate.DegreeTransfer.P006.m2134), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2152), (EN.Certificate.SharedKeys.v21369, EN.Certificate.DegreeTransfer.P006.m2135), (EN.Certificate.SharedKeys.v21424, EN.Certificate.DegreeTransfer.P006.m2162), (EN.Certificate.SharedKeys.v21458, EN.Certificate.DegreeTransfer.P006.m2136), (EN.Certificate.SharedKeys.v21486, EN.Certificate.DegreeTransfer.P006.m2153), (EN.Certificate.SharedKeys.v21511, EN.Certificate.DegreeTransfer.P006.m2137)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-409523) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows03184
end
