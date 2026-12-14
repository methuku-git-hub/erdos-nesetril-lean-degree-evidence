module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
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
public import ENReplay.Keys.P010
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3989645) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17169, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19276, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20900, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17485, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21206, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21405, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21470, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (6109825659660146707217949073656815) 4618791444581972995622963851856707584, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04334, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16091, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16110, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21028, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21283, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21436, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21470, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (417109206023609230678638368295106979) 13856374333745918986868891555570122752, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04333, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17058, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17169, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17323, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20884, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20900, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21028, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20206, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21388, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21405, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21436, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21470, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3238215) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04332, EN.Certificate.DegreeTransfer.P006.m2085), (EN.Certificate.SharedKeys.v17064, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17330, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19208, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19276, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20884, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20900, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21028, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21049, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21174, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21206, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21283, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21388, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21405, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21436, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21470, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (3238215) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (454819560095311635407418275688064853) 13856374333745918986868891555570122752, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04331, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17453, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17485, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17543, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20206, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21169, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21198, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21277, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21312, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21174, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21206, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21283, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21321, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21388, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21405, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21436, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21470, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1277449) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01736, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04341, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04461, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07735, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08089, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08122, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11141, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08122, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11141, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11188, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11587, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11814, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11897, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (259287) 33554432, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01737, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04340, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04461, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07734, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08089, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08122, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11140, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08122, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11140, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11187, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11587, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11812, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11897, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2584845) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01735, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07424, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07734, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07735, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08089, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10935, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11140, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11141, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10935, EN.Certificate.DegreeTransfer.P002.m0871), (EN.Certificate.SharedKeys.v11140, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11141, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11766, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11812, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11814, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11897, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1688527) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01734, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07456, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07806, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08122, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10935, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11140, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11141, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11550, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10966, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11187, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11188, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11587, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11766, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11812, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11814, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11897, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1688527) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-505) 8388608, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04341, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16068, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16111, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17170, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17395, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17403, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19270, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17403, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19270, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19278, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19824, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20903, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21053, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17490, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17582, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20286, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20563, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20299, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20299, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21210, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21326, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21409, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21471, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1271615774199633575663396984521) 20282409603651670423947251286016, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04340, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16092, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16111, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17324, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17395, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17403, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19731, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17403, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19731, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19740, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19824, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21030, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21053, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17549, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17582, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20467, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20563, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20482, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20482, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21288, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21326, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21437, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21471, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3306471) 67108864, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04339, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17059, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17170, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17324, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17395, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19202, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19270, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19731, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19202, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19270, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19731, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20885, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20903, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21030, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21053, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20208, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20286, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20467, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20563, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21170, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21170, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21392, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21409, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21437, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21471, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (996409) 16777216, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04338, EN.Certificate.DegreeTransfer.P006.m2085), (EN.Certificate.SharedKeys.v17066, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17333, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17403, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19202, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19270, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19731, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19815, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19210, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19278, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19740, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19824, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20885, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20903, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21030, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21053, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20221, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20299, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20482, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21170, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21178, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21210, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21288, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21326, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21392, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21409, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21437, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21471, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (996409) 16777216, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (188486555213851571174687228287119827) 1539597148193990998540987950618902528, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04337, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17458, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17490, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17549, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17582, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20208, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20286, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20467, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20563, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20221, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20299, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20482, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21170, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20221, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20299, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20482, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20578, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21170, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21202, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21279, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21317, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21178, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21210, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21288, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21326, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21392, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21409, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21437, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21471, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-642835) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01749, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04348, EN.Certificate.DegreeTransfer.P006.m2098), (EN.Certificate.SharedKeys.v04465, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07800, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08099, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07742, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08100, EN.Certificate.DegreeTransfer.P002.m0873), (EN.Certificate.SharedKeys.v11148, EN.Certificate.DegreeTransfer.P002.m0875), (EN.Certificate.SharedKeys.v11555, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07814, EN.Certificate.DegreeTransfer.P002.m0877), (EN.Certificate.SharedKeys.v08126, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11182, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11561, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11155, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11562, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11821, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11902, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2220413) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01750, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04347, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04465, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07741, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08099, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07799, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08100, EN.Certificate.DegreeTransfer.P002.m0873), (EN.Certificate.SharedKeys.v11147, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11555, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07813, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08126, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11154, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11561, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11181, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11562, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11819, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11902, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5609987) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01747, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07431, EN.Certificate.DegreeTransfer.P006.m2099), (EN.Certificate.SharedKeys.v07799, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07742, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08100, EN.Certificate.DegreeTransfer.P002.m0873), (EN.Certificate.SharedKeys.v10948, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11147, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11148, EN.Certificate.DegreeTransfer.P002.m0875), (EN.Certificate.SharedKeys.v11555, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10955, EN.Certificate.DegreeTransfer.P002.m0878), (EN.Certificate.SharedKeys.v11181, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11155, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11562, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11771, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11819, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11821, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11902, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (395025) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01748, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07430, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07741, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07800, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08099, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10948, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11147, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11148, EN.Certificate.DegreeTransfer.P002.m0875), (EN.Certificate.SharedKeys.v11555, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10954, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11154, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11182, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11561, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11771, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11819, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11821, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11902, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-928373) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01746, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07461, EN.Certificate.DegreeTransfer.P002.m0868), (EN.Certificate.SharedKeys.v07813, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v07814, EN.Certificate.DegreeTransfer.P002.m0877), (EN.Certificate.SharedKeys.v08126, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v10954, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11154, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11182, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11561, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v10955, EN.Certificate.DegreeTransfer.P002.m0878), (EN.Certificate.SharedKeys.v11181, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11155, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11562, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11771, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11819, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11821, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11902, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (345662830398054163275087509229) 2535301200456458802993406410752, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04348, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16069, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16112, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17171, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17397, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17182, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17402, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19271, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19816, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17404, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19272, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19817, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19277, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19823, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20904, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21054, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17491, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17583, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20287, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20564, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20298, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20577, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21203, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21318, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20300, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20579, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21204, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21319, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21209, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21325, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21410, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3754873241410908963894132723917) 20282409603651670423947251286016, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04347, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16093, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16112, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17326, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17397, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17331, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17402, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19732, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19816, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17404, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19733, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19817, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19739, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19823, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21031, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21054, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17550, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17583, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20468, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20564, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20481, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20577, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21280, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21318, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20483, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20579, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21281, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21319, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21287, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21325, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21438, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4573496363417749724989958577) 277298568799925181577403826176, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04346, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17060, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17171, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17326, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17397, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19203, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19271, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19732, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19816, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19204, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19272, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19733, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19817, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20886, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20904, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21031, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21054, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20209, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20287, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20468, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20564, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21171, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21203, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21280, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21318, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21172, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21204, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21281, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21319, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21393, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21410, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21438, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (10373263) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04345, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17065, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17182, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17331, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17402, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19203, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19271, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19732, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19816, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19209, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19277, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19739, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19823, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20886, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20904, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21031, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21054, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20220, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20298, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20481, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20577, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21171, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21203, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21280, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21318, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21177, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21209, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21287, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21325, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21393, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21410, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21438, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1457613) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04344, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17067, EN.Certificate.DegreeTransfer.P006.m2095), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17334, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17404, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19204, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19272, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19733, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19817, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19209, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19277, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19739, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19823, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20886, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20904, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21031, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21054, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20222, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20300, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20483, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20579, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21172, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21204, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21281, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21319, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21177, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21209, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21287, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21325, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21393, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21410, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21438, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (7053075) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04343, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17459, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17491, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17550, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17583, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20209, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20287, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20468, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20564, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20220, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20298, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20481, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20577, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21171, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21203, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21280, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21318, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20222, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20300, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20483, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20579, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21172, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21204, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21281, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21319, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21177, EN.Certificate.DegreeTransfer.P006.m2089), (EN.Certificate.SharedKeys.v21209, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21287, EN.Certificate.DegreeTransfer.P006.m2075), (EN.Certificate.SharedKeys.v21325, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21393, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21410, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21438, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21472, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (354969098155935490093929159086615537) 8096088876670429979786176401336434688, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20905, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21055, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17483, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21411, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21473, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1441547393899263389073440179465439729) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04352, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16095, EN.Certificate.DegreeTransfer.P006.m2061), (EN.Certificate.SharedKeys.v16113, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21032, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21055, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21439, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21473, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-353240793669900454136728640965507879) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04351, EN.Certificate.DegreeTransfer.P006.m2100), (EN.Certificate.SharedKeys.v17069, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20887, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20905, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21032, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21055, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21394, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21411, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21439, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21473, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-976009) 33554432, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-976009) 33554432, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04351, EN.Certificate.DegreeTransfer.P006.m2100), (EN.Certificate.SharedKeys.v17069, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20887, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20905, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21032, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21055, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21394, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21411, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21439, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21473, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (492537781067700523430589640595588219) 48576533260022579878717058408018608128, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04350, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17452, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17483, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17542, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21173, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21211, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21282, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21327, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21394, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21411, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21439, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21473, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2193551) 33554432, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04359, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16072, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16114, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17187, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17407, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17408, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19281, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17408, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19281, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19282, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19829, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20907, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21058, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17486, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17577, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20292, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20570, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20293, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20293, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21215, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21332, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21413, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21474, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1622604311043478413995482664891) 10141204801825835211973625643008, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04358, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16094, EN.Certificate.DegreeTransfer.P006.m2101), (EN.Certificate.SharedKeys.v16114, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17337, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17407, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17408, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19744, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17408, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19744, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19745, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19829, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21034, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21058, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17545, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17577, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20474, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20570, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20475, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20475, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21286, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21332, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21440, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21474, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (3891940108084637622481107196842707) 15333501660360662840504121972228096, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04357, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17070, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17187, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17337, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17407, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19213, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19281, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19744, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19213, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19281, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19744, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20888, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20907, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21034, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21058, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20214, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20292, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20474, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20570, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21175, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21175, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21396, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21413, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21440, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21474, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4977937) 67108864, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04356, EN.Certificate.DegreeTransfer.P006.m2085), (EN.Certificate.SharedKeys.v17071, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17188, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17339, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17408, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19213, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19281, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19744, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19828, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19214, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19282, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19745, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19829, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20888, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20907, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21034, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21058, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20215, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20293, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20475, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21175, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21176, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21215, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21286, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21332, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21396, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21413, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21440, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21474, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (4977937) 67108864, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (432088541713031138448267079304849) 7666750830180331420252060986114048, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04355, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17454, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17486, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17545, EN.Certificate.DegreeTransfer.P006.m2069), (EN.Certificate.SharedKeys.v17577, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20214, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20292, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20474, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20570, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20215, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20293, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20475, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21175, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20215, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20293, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20475, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20571, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21175, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21214, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21285, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21331, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21176, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21215, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21286, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21332, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21396, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21413, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21440, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21474, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2066049) 33554432, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01704, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04365, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04451, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07827, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08071, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08111, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11202, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08111, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11202, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11235, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11581, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11826, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11885, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1526227) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01708, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04322, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04451, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07715, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08071, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08111, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11120, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08111, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11120, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11174, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11581, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11790, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11885, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (166887) 33554432, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01703, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07411, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07715, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07827, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08071, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10931, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11120, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11202, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10931, EN.Certificate.DegreeTransfer.P002.m0871), (EN.Certificate.SharedKeys.v11120, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11202, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11762, EN.Certificate.DegreeTransfer.P006.m2103), (EN.Certificate.SharedKeys.v11790, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11826, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11885, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (910283) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01702, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07443, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07847, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08111, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10931, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11120, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11202, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11530, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10960, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11174, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11235, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11581, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11762, EN.Certificate.DegreeTransfer.P006.m2103), (EN.Certificate.SharedKeys.v11790, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11826, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11885, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (910283) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10960866437855962668275733475) 10141204801825835211973625643008, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04365, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16073, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16115, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17190, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17410, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17414, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19284, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17414, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19284, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19289, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19840, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20912, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21066, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17493, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21414, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21475, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-395697) 8388608, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04364, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16089, EN.Certificate.DegreeTransfer.P006.m2101), (EN.Certificate.SharedKeys.v16115, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17341, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17410, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17414, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19751, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17414, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19751, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19756, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19840, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21037, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21066, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P006.m2104), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21441, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21475, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1671067) 67108864, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04363, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17073, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17190, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17341, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17410, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19216, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19284, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19751, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19216, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19284, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19751, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20889, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20912, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21037, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21066, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20225, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21397, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21414, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21441, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21475, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (30137) 524288, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04362, EN.Certificate.DegreeTransfer.P006.m2085), (EN.Certificate.SharedKeys.v17076, EN.Certificate.DegreeTransfer.P006.m2086), (EN.Certificate.SharedKeys.v17193, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17414, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19216, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19284, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19751, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19835, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19221, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19289, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19756, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19840, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20889, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20912, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21037, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21066, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21185, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21397, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21414, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21441, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21475, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (30137) 524288, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6476239) 67108864, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04361, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17461, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17493, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P006.m2104), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20225, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20229, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20307, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21185, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21228, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21298, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21350, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21397, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21414, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21441, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21475, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (911723) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01720, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04371, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04456, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07834, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08083, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07834, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08083, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11208, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11536, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07853, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08116, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11215, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11215, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11831, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11891, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3144265) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01724, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04328, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04456, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07728, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08083, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07728, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08083, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11126, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11536, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07792, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08116, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11133, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11133, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11796, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11891, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2782809) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01719, EN.Certificate.DegreeTransfer.P002.m0866), (EN.Certificate.SharedKeys.v07418, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07728, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07834, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08083, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10937, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11126, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11208, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11536, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10944, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11133, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11215, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11767, EN.Certificate.DegreeTransfer.P006.m2105), (EN.Certificate.SharedKeys.v11796, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11831, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11891, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (2782809) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (713137) 33554432, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01718, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07449, EN.Certificate.DegreeTransfer.P002.m0868), (EN.Certificate.SharedKeys.v07792, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v07853, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08116, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v10944, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11133, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11215, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v10944, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11133, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11215, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11543, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11767, EN.Certificate.DegreeTransfer.P006.m2105), (EN.Certificate.SharedKeys.v11796, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11831, EN.Certificate.DegreeTransfer.P006.m2102), (EN.Certificate.SharedKeys.v11891, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (159408584671432643575097866852941349) 6928187166872959493434445777785061376, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04371, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16074, EN.Certificate.DegreeTransfer.P006.m2029), (EN.Certificate.SharedKeys.v16116, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17191, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17412, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17191, EN.Certificate.DegreeTransfer.P006.m2033), (EN.Certificate.SharedKeys.v17412, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19285, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19836, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17415, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19286, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19286, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20913, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21067, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17494, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21415, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21476, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-672245) 8388608, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04370, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v16090, EN.Certificate.DegreeTransfer.P006.m2101), (EN.Certificate.SharedKeys.v16116, EN.Certificate.DegreeTransfer.P006.m2030), (EN.Certificate.SharedKeys.v17343, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17412, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v17343, EN.Certificate.DegreeTransfer.P006.m2063), (EN.Certificate.SharedKeys.v17412, EN.Certificate.DegreeTransfer.P006.m2034), (EN.Certificate.SharedKeys.v19752, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19836, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v17349, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17415, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19753, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19753, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v21038, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21067, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P006.m2104), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21442, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21476, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1515207779562611606965919134529674783) 13856374333745918986868891555570122752, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04369, EN.Certificate.DegreeTransfer.P006.m2093), (EN.Certificate.SharedKeys.v17074, EN.Certificate.DegreeTransfer.P006.m2077), (EN.Certificate.SharedKeys.v17191, EN.Certificate.DegreeTransfer.P006.m2031), (EN.Certificate.SharedKeys.v17343, EN.Certificate.DegreeTransfer.P006.m2062), (EN.Certificate.SharedKeys.v17412, EN.Certificate.DegreeTransfer.P006.m2032), (EN.Certificate.SharedKeys.v19217, EN.Certificate.DegreeTransfer.P006.m2078), (EN.Certificate.SharedKeys.v19285, EN.Certificate.DegreeTransfer.P006.m2035), (EN.Certificate.SharedKeys.v19752, EN.Certificate.DegreeTransfer.P006.m2064), (EN.Certificate.SharedKeys.v19836, EN.Certificate.DegreeTransfer.P006.m2036), (EN.Certificate.SharedKeys.v19218, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19286, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19753, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v20890, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20913, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21038, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21067, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v21180, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21398, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21415, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21442, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21476, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (7338423) 67108864, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1317119) 33554432, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04368, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17077, EN.Certificate.DegreeTransfer.P006.m2095), (EN.Certificate.SharedKeys.v17194, EN.Certificate.DegreeTransfer.P006.m2037), (EN.Certificate.SharedKeys.v17349, EN.Certificate.DegreeTransfer.P006.m2065), (EN.Certificate.SharedKeys.v17415, EN.Certificate.DegreeTransfer.P006.m2038), (EN.Certificate.SharedKeys.v19218, EN.Certificate.DegreeTransfer.P006.m2079), (EN.Certificate.SharedKeys.v19286, EN.Certificate.DegreeTransfer.P006.m2039), (EN.Certificate.SharedKeys.v19753, EN.Certificate.DegreeTransfer.P006.m2066), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2040), (EN.Certificate.SharedKeys.v19218, EN.Certificate.DegreeTransfer.P006.m2087), (EN.Certificate.SharedKeys.v19286, EN.Certificate.DegreeTransfer.P006.m2041), (EN.Certificate.SharedKeys.v19753, EN.Certificate.DegreeTransfer.P006.m2067), (EN.Certificate.SharedKeys.v19837, EN.Certificate.DegreeTransfer.P006.m2042), (EN.Certificate.SharedKeys.v20890, EN.Certificate.DegreeTransfer.P006.m2080), (EN.Certificate.SharedKeys.v20913, EN.Certificate.DegreeTransfer.P006.m2043), (EN.Certificate.SharedKeys.v21038, EN.Certificate.DegreeTransfer.P006.m2068), (EN.Certificate.SharedKeys.v21067, EN.Certificate.DegreeTransfer.P006.m2044), (EN.Certificate.SharedKeys.v20230, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21398, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21415, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21442, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21476, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-634319966166968333419605503149252541) 13856374333745918986868891555570122752, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04367, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v17462, EN.Certificate.DegreeTransfer.P006.m2090), (EN.Certificate.SharedKeys.v17494, EN.Certificate.DegreeTransfer.P006.m2045), (EN.Certificate.SharedKeys.v17548, EN.Certificate.DegreeTransfer.P006.m2104), (EN.Certificate.SharedKeys.v17589, EN.Certificate.DegreeTransfer.P006.m2046), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P006.m2081), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P006.m2047), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P006.m2070), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2048), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P006.m2088), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P006.m2049), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P006.m2071), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P006.m2050), (EN.Certificate.SharedKeys.v21180, EN.Certificate.DegreeTransfer.P006.m2082), (EN.Certificate.SharedKeys.v21226, EN.Certificate.DegreeTransfer.P006.m2051), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m2072), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m2052), (EN.Certificate.SharedKeys.v20230, EN.Certificate.DegreeTransfer.P006.m2091), (EN.Certificate.SharedKeys.v20308, EN.Certificate.DegreeTransfer.P006.m2053), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P006.m2073), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P006.m2054), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P006.m2083), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2055), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2074), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2056), (EN.Certificate.SharedKeys.v21181, EN.Certificate.DegreeTransfer.P006.m2097), (EN.Certificate.SharedKeys.v21227, EN.Certificate.DegreeTransfer.P006.m2057), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m2096), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m2058), (EN.Certificate.SharedKeys.v21398, EN.Certificate.DegreeTransfer.P006.m2084), (EN.Certificate.SharedKeys.v21415, EN.Certificate.DegreeTransfer.P006.m2059), (EN.Certificate.SharedKeys.v21442, EN.Certificate.DegreeTransfer.P006.m2076), (EN.Certificate.SharedKeys.v21476, EN.Certificate.DegreeTransfer.P006.m2060)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1177961) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01757, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04376, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04468, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11261, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07872, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11261, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11261, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11836, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11907, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-223055) 33554432, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01758, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04375, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04468, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11260, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07871, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08140, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11260, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11260, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11610, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11835, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11907, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03120
end
