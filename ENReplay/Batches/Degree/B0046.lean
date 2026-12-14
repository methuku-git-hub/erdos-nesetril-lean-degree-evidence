module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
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
namespace EN.Certificate.ReplayDegreeRows.Rows02944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1309033) 67108864, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00602, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02252, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02942, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03074, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03478, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03097, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03532, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03614, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03716, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-367385) 33554432, #[(⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01671, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04278, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04440, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06590, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06971, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06639, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06997, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09323, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09473, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11599, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11754, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-35661) 4194304, #[(⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01676, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04202, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04440, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05800, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06971, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06997, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08526, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09473, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07389, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11754, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (260463) 67108864, #[(⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01670, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05371, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05800, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06590, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06971, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08441, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08526, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09323, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09473, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11599, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11754, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-847819) 67108864, #[(⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01669, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05406, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06639, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06997, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08441, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08526, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09323, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09473, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11599, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11754, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01667 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-575351) 67108864, #[(⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01668, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07194, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07389, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10014, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10209, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11599, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11754, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (45981) 16777216, #[(⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01539, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04154, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04398, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05690, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06860, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06914, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08480, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09406, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07360, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07986, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10115, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10797, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10142, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10829, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11344, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11684, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (267451) 33554432, #[(⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01534, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04277, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04398, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06464, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06860, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06513, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06914, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09222, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09406, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07683, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07986, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10479, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10797, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10584, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10829, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11529, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11684, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (29675) 8388608, #[(⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01533, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05217, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05690, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06464, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06860, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08340, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08480, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09222, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09406, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09860, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10115, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10479, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10797, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v11119, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11344, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11529, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11684, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (38711) 33554432, #[(⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01532, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05308, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06513, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06914, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08340, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08480, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09222, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09406, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09951, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10142, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10584, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10829, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11119, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11344, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11529, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11684, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01530 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (360023) 67108864, #[(⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01531, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07160, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07360, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07683, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07986, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09860, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10115, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10479, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10797, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v09951, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10142, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10584, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10829, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11119, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11344, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11529, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11684, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (661115) 67108864, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04278, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16051, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16100, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16978, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17259, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17268, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18899, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19367, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20865, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21004, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17317, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17387, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19590, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19711, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19599, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19720, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20982, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21018, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21142, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21265, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21338, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (123279) 67108864, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04277, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16061, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16100, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17004, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17259, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17268, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18911, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19367, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17302, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21004, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17162, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17387, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19183, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19711, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19192, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19720, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20874, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21018, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21265, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-32653) 33554432, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04276, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16880, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16978, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17004, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17259, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18846, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18899, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18911, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19367, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20865, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21004, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19083, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19590, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19183, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19711, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20844, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20982, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20874, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21018, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21142, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21265, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21338, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4747) 2097152, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04275, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16887, EN.Certificate.DegreeTransfer.P006.m2003), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17268, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18846, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18899, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18911, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19367, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20865, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21004, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19092, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19599, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19192, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19720, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20844, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20982, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20874, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21018, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21338, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1196269) 67108864, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04274, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17038, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17302, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19070, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19569, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20865, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21004, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21142, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21265, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21338, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows02944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04272 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1213) 4194304, #[(⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04273, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17052, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17317, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17162, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17387, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19083, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19590, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19183, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19711, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19092, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19599, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19192, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19720, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20844, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20982, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20874, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21018, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20127, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20198, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21142, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21265, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21122, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21147, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21165, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21270, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21292, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21338, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21347, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21378, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-85257) 33554432, #[(⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00632, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01555, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01805, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02837, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03391, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02837, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03391, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03545, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03728, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-356481) 16777216, #[(⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00629, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01692, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01805, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03053, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03391, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03053, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03391, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03630, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03728, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00627 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1179979) 67108864, #[(⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00628, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02120, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02837, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03053, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03391, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03155, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03545, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03630, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03728, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1179979) 67108864, #[(⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-152789) 33554432, #[(⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01688, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04284, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04446, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06604, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06984, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06604, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06984, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09329, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09479, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11604, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11759, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4585) 16777216, #[(⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01692, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04207, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04446, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05807, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06984, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05807, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06984, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08532, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09479, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07394, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11759, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-189919) 67108864, #[(⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01687, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05385, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05807, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06604, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06984, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08455, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08532, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09329, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09479, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11253, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11604, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11759, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-189919) 67108864, #[(⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01685 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1892877) 67108864, #[(⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01686, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07200, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07394, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11253, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11604, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11759, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1432509) 67108864, #[(⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01555, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04159, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04404, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05702, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06873, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05702, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06873, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08486, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09411, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07365, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07992, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10121, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10121, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11350, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11690, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-539265) 33554432, #[(⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01551, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04283, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04404, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06471, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06873, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06471, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06873, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09228, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09411, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07689, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07992, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10493, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10493, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11535, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11690, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (145675) 33554432, #[(⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01550, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05231, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05702, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06471, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06873, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08347, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08486, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09228, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09411, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09874, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10121, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10493, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v11125, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11350, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11535, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11690, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (145675) 33554432, #[(⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01548 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1365607) 67108864, #[(⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01549, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07166, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07365, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07689, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07992, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09874, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10121, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10493, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v09874, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10121, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10493, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10803, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11125, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11350, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11535, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11690, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (75177) 67108864, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04284, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16052, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16101, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16980, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17261, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16980, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17261, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18900, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19368, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20866, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21005, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17318, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17388, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19592, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19592, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20983, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21019, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2011), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2012), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21339, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21379, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-304129) 16777216, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04283, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16062, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16101, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17005, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17261, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17005, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17261, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18912, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19368, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17303, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21005, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17163, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17388, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19185, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19185, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20875, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21019, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2012), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21379, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-294947) 67108864, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04282, EN.Certificate.DegreeTransfer.P006.m2006), (EN.Certificate.SharedKeys.v16881, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16980, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17005, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17261, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18847, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18900, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18912, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19368, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20831, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20866, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21005, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19085, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19592, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19185, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20845, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20983, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20875, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21019, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2011), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2012), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21339, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21379, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-294947) 67108864, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-89795) 8388608, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04281, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17039, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17303, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17368, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20831, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20866, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20962, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21005, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20128, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2011), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2012), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21339, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21379, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04279 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (215155) 67108864, #[(⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04280, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17053, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17318, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17163, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17388, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19085, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19592, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19185, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19085, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19592, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19185, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19713, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20845, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20983, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20875, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21019, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20128, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20199, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2011), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2012), (EN.Certificate.SharedKeys.v21108, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21157, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21293, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21339, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21348, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21379, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (70343) 67108864, #[(⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01576, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04166, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04410, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05716, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06880, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05756, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06920, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08496, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09417, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07341, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07960, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10122, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10804, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10148, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10835, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11357, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11697, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-300219) 67108864, #[(⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01571, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04290, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04410, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06478, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06880, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06520, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06920, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09235, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09417, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v07659, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07960, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10486, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10804, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10542, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10835, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11542, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11697, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (210533) 33554432, #[(⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01570, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05238, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05716, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06478, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06880, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08360, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08496, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09235, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09417, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09867, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10122, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10486, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10804, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11132, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11357, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11542, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11697, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1456501) 33554432, #[(⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01569, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05315, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05756, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06520, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06920, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08360, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08496, EN.Certificate.DegreeTransfer.P006.m2007), (EN.Certificate.SharedKeys.v09235, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09417, EN.Certificate.DegreeTransfer.P006.m2008), (EN.Certificate.SharedKeys.v09916, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10148, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10542, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10835, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11132, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11357, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11542, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11697, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01567 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (50045) 33554432, #[(⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01568, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07140, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07341, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07659, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07960, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09867, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10122, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10486, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10804, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09916, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10148, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10542, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10835, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11132, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11357, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11542, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11697, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (225363) 67108864, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04291, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16053, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16102, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16981, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17262, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16994, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17269, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18901, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19369, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20867, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21006, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17315, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17385, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19591, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19712, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19596, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19717, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20984, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21020, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21148, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21271, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21340, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1727589) 67108864, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04290, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16063, EN.Certificate.DegreeTransfer.P006.m1999), (EN.Certificate.SharedKeys.v16102, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v17006, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17262, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17269, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18913, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19369, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17304, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21006, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17160, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17385, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19184, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19712, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19189, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19717, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20876, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21020, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21271, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-208103) 16777216, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04289, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16882, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16981, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17006, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17262, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18848, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18901, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18913, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19369, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20867, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21006, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19084, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19591, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19184, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19712, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20846, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20984, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20876, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21020, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21340, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2305113) 67108864, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04288, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v16888, EN.Certificate.DegreeTransfer.P006.m2003), (EN.Certificate.SharedKeys.v16994, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17269, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18848, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18901, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18913, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19369, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20867, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21006, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19089, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19596, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19189, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19717, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20846, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20984, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20876, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21020, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21148, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21271, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21340, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (569847) 16777216, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04287, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17040, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17304, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17369, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19071, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19570, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20832, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20867, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20963, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21006, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21148, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21271, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21340, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04285 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (869549) 67108864, #[(⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04286, EN.Certificate.DegreeTransfer.P006.m1998), (EN.Certificate.SharedKeys.v17050, EN.Certificate.DegreeTransfer.P006.m2005), (EN.Certificate.SharedKeys.v17315, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17160, EN.Certificate.DegreeTransfer.P006.m2001), (EN.Certificate.SharedKeys.v17385, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19084, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19591, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19184, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19712, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19089, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19596, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19189, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19717, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20846, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20984, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20876, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21020, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21107, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21143, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21156, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21266, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21116, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21148, EN.Certificate.DegreeTransfer.P006.m1969), (EN.Certificate.SharedKeys.v21162, EN.Certificate.DegreeTransfer.P006.m1997), (EN.Certificate.SharedKeys.v21271, EN.Certificate.DegreeTransfer.P006.m1970), (EN.Certificate.SharedKeys.v21294, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21340, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21349, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21380, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-535929) 33554432, #[(⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00657, EN.Certificate.DegreeTransfer.P003.m0998), (EN.Certificate.SharedKeys.v01597, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01818, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02879, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03408, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03491, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03578, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03745, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-535929) 33554432, #[(⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-7215941) 67108864, #[(⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00656, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02059, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02879, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02879, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03408, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03116, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03578, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03578, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03745, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00654 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-28369) 524288, #[(⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00655, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02270, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03491, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03116, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03578, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03578, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03745, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-492673) 16777216, #[(⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01592, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04416, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06485, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06887, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06541, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06933, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09249, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09430, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07695, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08006, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10507, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10816, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10605, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10869, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11567, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11722, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1460523) 67108864, #[(⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01597, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04172, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04416, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05723, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06887, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06933, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08503, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09430, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07371, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08006, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10129, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10816, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10175, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10869, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11385, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11722, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-627463) 67108864, #[(⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01591, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05245, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05723, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06485, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06887, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08367, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08503, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09249, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09430, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09881, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10129, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10507, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10816, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11160, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11385, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11567, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11722, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-999215) 67108864, #[(⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01590, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05336, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06541, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06933, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08367, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08503, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09249, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09430, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09965, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10175, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10605, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10869, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11160, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11385, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11567, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11722, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01588 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-37757) 33554432, #[(⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01589, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07173, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07371, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07695, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v08006, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09881, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10129, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10507, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10816, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09965, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10175, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10605, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10869, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11160, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11385, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11567, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11722, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (916335) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16054, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16103, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16982, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17263, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17270, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19370, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17306, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20457, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21267, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21274, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (916335) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16054, EN.Certificate.DegreeTransfer.P006.m1941), (EN.Certificate.SharedKeys.v16103, EN.Certificate.DegreeTransfer.P006.m1942), (EN.Certificate.SharedKeys.v16982, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v17263, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v17270, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v19370, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v17306, EN.Certificate.DegreeTransfer.P006.m1957), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1958), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20457, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21267, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21274, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1715231) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04295, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16883, EN.Certificate.DegreeTransfer.P006.m1974), (EN.Certificate.SharedKeys.v16982, EN.Certificate.DegreeTransfer.P006.m1943), (EN.Certificate.SharedKeys.v16982, EN.Certificate.DegreeTransfer.P006.m1975), (EN.Certificate.SharedKeys.v17263, EN.Certificate.DegreeTransfer.P006.m1944), (EN.Certificate.SharedKeys.v18849, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19370, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19065, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19065, EN.Certificate.DegreeTransfer.P006.m1982), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1959), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1983), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1960), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21109, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21267, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21295, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1939953) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04294, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v16889, EN.Certificate.DegreeTransfer.P006.m2003), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P006.m1945), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P006.m2000), (EN.Certificate.SharedKeys.v17270, EN.Certificate.DegreeTransfer.P006.m1946), (EN.Certificate.SharedKeys.v18849, EN.Certificate.DegreeTransfer.P006.m1976), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1947), (EN.Certificate.SharedKeys.v18902, EN.Certificate.DegreeTransfer.P006.m1977), (EN.Certificate.SharedKeys.v19370, EN.Certificate.DegreeTransfer.P006.m1948), (EN.Certificate.SharedKeys.v19074, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v19074, EN.Certificate.DegreeTransfer.P006.m2004), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1961), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m2002), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1962), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1984), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1963), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1985), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1964), (EN.Certificate.SharedKeys.v21123, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2013), (EN.Certificate.SharedKeys.v21274, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21295, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (32255) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04293, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17042, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17306, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19065, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19074, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20129, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20457, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21109, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21267, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21123, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2013), (EN.Certificate.SharedKeys.v21274, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21295, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04292 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (32255) 67108864, #[(⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04293, EN.Certificate.DegreeTransfer.P006.m1940), (EN.Certificate.SharedKeys.v17042, EN.Certificate.DegreeTransfer.P006.m1990), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P006.m1949), (EN.Certificate.SharedKeys.v17306, EN.Certificate.DegreeTransfer.P006.m1991), (EN.Certificate.SharedKeys.v17372, EN.Certificate.DegreeTransfer.P006.m1950), (EN.Certificate.SharedKeys.v19065, EN.Certificate.DegreeTransfer.P006.m1978), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P006.m1951), (EN.Certificate.SharedKeys.v19564, EN.Certificate.DegreeTransfer.P006.m1979), (EN.Certificate.SharedKeys.v19685, EN.Certificate.DegreeTransfer.P006.m1952), (EN.Certificate.SharedKeys.v19074, EN.Certificate.DegreeTransfer.P006.m1992), (EN.Certificate.SharedKeys.v19174, EN.Certificate.DegreeTransfer.P006.m1953), (EN.Certificate.SharedKeys.v19574, EN.Certificate.DegreeTransfer.P006.m1993), (EN.Certificate.SharedKeys.v19695, EN.Certificate.DegreeTransfer.P006.m1954), (EN.Certificate.SharedKeys.v20833, EN.Certificate.DegreeTransfer.P006.m1980), (EN.Certificate.SharedKeys.v20868, EN.Certificate.DegreeTransfer.P006.m1955), (EN.Certificate.SharedKeys.v20965, EN.Certificate.DegreeTransfer.P006.m1981), (EN.Certificate.SharedKeys.v21008, EN.Certificate.DegreeTransfer.P006.m1956), (EN.Certificate.SharedKeys.v20129, EN.Certificate.DegreeTransfer.P006.m1994), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1965), (EN.Certificate.SharedKeys.v20190, EN.Certificate.DegreeTransfer.P006.m1995), (EN.Certificate.SharedKeys.v20457, EN.Certificate.DegreeTransfer.P006.m1966), (EN.Certificate.SharedKeys.v21109, EN.Certificate.DegreeTransfer.P006.m1986), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1967), (EN.Certificate.SharedKeys.v21144, EN.Certificate.DegreeTransfer.P006.m1987), (EN.Certificate.SharedKeys.v21267, EN.Certificate.DegreeTransfer.P006.m1968), (EN.Certificate.SharedKeys.v21123, EN.Certificate.DegreeTransfer.P006.m1996), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2009), (EN.Certificate.SharedKeys.v21154, EN.Certificate.DegreeTransfer.P006.m2013), (EN.Certificate.SharedKeys.v21274, EN.Certificate.DegreeTransfer.P006.m2010), (EN.Certificate.SharedKeys.v21295, EN.Certificate.DegreeTransfer.P006.m1988), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1971), (EN.Certificate.SharedKeys.v21341, EN.Certificate.DegreeTransfer.P006.m1989), (EN.Certificate.SharedKeys.v21381, EN.Certificate.DegreeTransfer.P006.m1972)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-521261) 67108864, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00676, EN.Certificate.DegreeTransfer.P003.m1004), (EN.Certificate.SharedKeys.v01618, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01831, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02921, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02976, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03441, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03599, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03758, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02992
end
