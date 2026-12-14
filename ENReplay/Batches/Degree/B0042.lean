module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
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
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (152683) 67108864, #[(⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01576, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04291, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09418, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10836, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-86631) 16777216, #[(⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01575, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05240, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06479, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08499, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09418, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-687499) 67108864, #[(⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08499, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09418, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09917, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10149, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10836, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (82147) 33554432, #[(⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01573, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07141, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07342, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07660, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09917, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10149, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10836, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11134, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11544, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-117749) 33554432, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17723, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17904, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18359, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18809, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18355, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18804, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19933, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19988, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20735, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2184837) 67108864, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04166, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16053, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16081, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17904, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18809, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18804, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19988, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20766, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (894525) 33554432, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04165, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16307, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16589, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17723, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17904, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18310, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18355, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18804, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20698, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20735, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20766, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (93365) 4194304, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04164, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16318, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17723, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17904, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18316, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18359, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18809, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20698, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20735, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20766, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (557741) 33554432, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04163, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16798, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17143, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18316, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18359, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18809, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19268, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19812, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19863, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19911, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19933, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19988, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20698, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20735, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20766, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-371887) 16777216, #[(⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04162, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16804, EN.Certificate.DegreeTransfer.P005.m1836), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17150, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18310, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18355, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18804, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19269, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19813, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19864, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19911, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19933, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19988, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20285, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20333, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20561, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20619, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20291, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20339, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20568, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20626, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20698, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20735, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20766, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20793, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2144589) 67108864, #[(⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00653, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01598, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01817, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02881, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03407, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03020, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03490, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03744, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-177331) 16777216, #[(⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00657, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01592, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01817, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02870, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03407, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03009, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03490, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03566, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03744, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22109) 16777216, #[(⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00652, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02058, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02870, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02881, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03407, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03115, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03566, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03744, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-694753) 33554432, #[(⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00651, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02269, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v03009, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03020, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03490, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03115, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03566, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03744, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318425) 33554432, #[(⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01598, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04173, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04417, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06888, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06934, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09431, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07372, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08007, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10817, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10177, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10871, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11724, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-244793) 67108864, #[(⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01597, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04417, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06486, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06888, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06542, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06934, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09250, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09431, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07695, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08007, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10508, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10817, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10606, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10871, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11569, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11724, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1020681) 67108864, #[(⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01596, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05247, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06486, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06888, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08370, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09250, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09431, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09882, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10508, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10817, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11162, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11569, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11724, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-796145) 33554432, #[(⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01595, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05338, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06542, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06934, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08370, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09250, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09431, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09966, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10177, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10606, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10871, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11162, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11569, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11724, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-691683) 33554432, #[(⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01594, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07174, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07372, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07695, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08007, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09882, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10508, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10817, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09966, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10177, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10606, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10871, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11162, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11569, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11724, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (206995) 67108864, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04173, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16008, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16082, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16381, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16652, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16659, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17906, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16849, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17222, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18364, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16849, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17222, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18364, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19935, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19991, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20336, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20623, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20343, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20631, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20739, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20797, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-406509) 67108864, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04172, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16054, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16082, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16590, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16652, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16598, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16659, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17877, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17906, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17222, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18751, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18767, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17222, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18751, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18767, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19968, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19991, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20565, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20623, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20573, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20631, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20770, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20797, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (12721) 4194304, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04171, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16308, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16381, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16590, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16652, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17702, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17877, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17906, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18311, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18751, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19273, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18311, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18751, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19273, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20288, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20336, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20565, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20623, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20702, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20739, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20770, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20797, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (396223) 33554432, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04170, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16321, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16598, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16659, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17702, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17877, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17906, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18325, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18364, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18767, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19273, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18325, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18364, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18767, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19273, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20295, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20343, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20573, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20631, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20702, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20739, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20770, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20797, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (124537) 8388608, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04169, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16805, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16849, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17152, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17222, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18311, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18751, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18806, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18325, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18364, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18767, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18815, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19273, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19818, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19869, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19917, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19935, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19968, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19991, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20288, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20336, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20565, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20623, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20295, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20343, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20573, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20631, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20702, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20739, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20770, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20797, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (124537) 8388608, #[(⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3751265) 67108864, #[(⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00673, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01619, EN.Certificate.DegreeTransfer.P002.m0830), (EN.Certificate.SharedKeys.v01830, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02978, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03436, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02923, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03442, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03602, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03757, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1704235) 33554432, #[(⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00676, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01613, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01830, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02912, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03436, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02967, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03442, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03587, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03757, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2747801) 67108864, #[(⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00671, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02142, EN.Certificate.DegreeTransfer.P002.m0833), (EN.Certificate.SharedKeys.v02967, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v02923, EN.Certificate.DegreeTransfer.P002.m0829), (EN.Certificate.SharedKeys.v03442, EN.Certificate.DegreeTransfer.P002.m0831), (EN.Certificate.SharedKeys.v03168, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03587, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03602, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03757, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (716309) 33554432, #[(⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 1, 0]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00672, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02137, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02912, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02978, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03436, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03168, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03587, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03602, EN.Certificate.DegreeTransfer.P002.m0832), (EN.Certificate.SharedKeys.v03757, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-274385) 8388608, #[(⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01619, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04179, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04424, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05739, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06902, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05765, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06928, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08513, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09438, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07378, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08014, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10137, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10824, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10170, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10864, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11394, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11731, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-503631) 67108864, #[(⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01618, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04300, EN.Certificate.DegreeTransfer.P005.m1849), (EN.Certificate.SharedKeys.v04424, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06500, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06902, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06528, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06928, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09257, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09438, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07699, EN.Certificate.DegreeTransfer.P005.m1850), (EN.Certificate.SharedKeys.v08014, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10515, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10824, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10599, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10864, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11576, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11731, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-366061) 8388608, #[(⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01617, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05261, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05739, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06500, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06902, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08384, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08513, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09257, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09438, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09889, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10137, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10515, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10824, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11169, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11394, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11576, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11731, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-179471) 16777216, #[(⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01616, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05324, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05765, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06528, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06928, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08384, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08513, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09257, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09438, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09959, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10170, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10599, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10864, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11169, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11394, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11576, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11731, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-600217) 16777216, #[(⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01615, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07181, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07378, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07699, EN.Certificate.DegreeTransfer.P005.m1850), (EN.Certificate.SharedKeys.v08014, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09889, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10137, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10515, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10824, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09959, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10170, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10599, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10864, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11169, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11394, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11576, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11731, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-510427) 67108864, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04179, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16009, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16083, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16383, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16654, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16387, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16658, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17725, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17907, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16850, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17223, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18357, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18363, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16850, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17223, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18357, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18363, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19936, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19992, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20337, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20624, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20342, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20630, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20740, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20798, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-102069) 8388608, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04178, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16055, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16083, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16592, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16654, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16596, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16658, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17878, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17907, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17223, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18752, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18766, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17223, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18752, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18766, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19969, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19992, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20566, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20624, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20572, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20630, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20771, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20798, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (95819) 16777216, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04177, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16310, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16383, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16592, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16654, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17704, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17725, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17878, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17907, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18312, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18357, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18752, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19274, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18312, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18357, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18752, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19274, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20289, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20337, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20566, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20624, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20703, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20740, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20771, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20798, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (21249) 4194304, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04176, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16319, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16387, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16596, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16658, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17704, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17725, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17878, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17907, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18324, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18363, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18766, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19274, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18324, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18363, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18766, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19274, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20294, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20342, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20572, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20630, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20703, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20740, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20771, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20798, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (212251) 33554432, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04175, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16806, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16850, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17153, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17223, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18312, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18357, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18752, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18807, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18324, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18363, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18766, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18814, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19274, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19316, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19819, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19870, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19918, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19936, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19969, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19992, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20289, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20337, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20566, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20624, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20294, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20342, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20572, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20630, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20703, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20740, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20771, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20798, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (212251) 33554432, #[(⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1740535) 67108864, #[(⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08517, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09443, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07330, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11400, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-238563) 8388608, #[(⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01634, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04313, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04429, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09277, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09443, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2474961) 67108864, #[(⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08517, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09277, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09443, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11175, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11400, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2474961) 67108864, #[(⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-278217) 33554432, #[(⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01632, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07134, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07330, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07653, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07954, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11175, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11400, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11582, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11737, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-919465) 67108864, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17726, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17908, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16852, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19322, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19877, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19931, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20741, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1300685) 67108864, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04184, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16057, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16084, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17908, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19877, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20772, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-188327) 33554432, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17726, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17908, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19275, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19322, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19877, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20704, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20741, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20772, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-188327) 33554432, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17726, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17908, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19275, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19322, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19877, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20704, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20741, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20772, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1975) 524288, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04182, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16797, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17142, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19275, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19317, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19820, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19871, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19909, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19931, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20704, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20741, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20772, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1660477) 67108864, #[(⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04181, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16808, EN.Certificate.DegreeTransfer.P005.m1836), (EN.Certificate.SharedKeys.v16852, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18365, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18816, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19280, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19322, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19826, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19877, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19909, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19931, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20296, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20344, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20574, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20632, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20704, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20741, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20772, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20799, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (903977) 67108864, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17727, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17909, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19932, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20742, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20800, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1039895) 33554432, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04189, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16058, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16085, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17882, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17909, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19959, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20773, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20800, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-36263) 4194304, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17727, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17882, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17909, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19276, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19276, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20705, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20742, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20773, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20800, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-36263) 4194304, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-597047) 67108864, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04187, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16799, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17144, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18360, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18810, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19276, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19318, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19821, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19872, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19910, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19932, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19959, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20297, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20345, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20575, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20633, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20705, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20742, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20773, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20800, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-597047) 67108864, #[(⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3430155) 67108864, #[(⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01656, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04197, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04435, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05789, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06953, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06959, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08522, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09455, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07349, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07974, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10156, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10850, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10163, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10857, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11420, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11749, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-28115) 1048576, #[(⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01655, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04306, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04435, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06563, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06953, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06577, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06959, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09290, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09455, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07671, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07974, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10557, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10850, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10564, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10857, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11594, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11749, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-115611) 4194304, #[(⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01654, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05352, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05789, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06563, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06953, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08430, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08522, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09290, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09455, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09924, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10156, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10557, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10850, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11195, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11420, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11594, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11749, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1516083) 33554432, #[(⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01653, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05366, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06577, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06959, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08430, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08522, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09290, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09455, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09931, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10163, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10564, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10857, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11195, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11420, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11594, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11749, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5870033) 67108864, #[(⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01652, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07148, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07349, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07671, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07974, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09924, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10156, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10557, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10850, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09931, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10163, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10564, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10857, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11195, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11420, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11594, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11749, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-23059) 67108864, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04197, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16012, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16086, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16392, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16663, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16664, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17728, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17911, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16844, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17216, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18361, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18812, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18362, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18813, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19321, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19876, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16853, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17227, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18366, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18818, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18367, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18819, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19325, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19881, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19934, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19990, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20349, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20638, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20350, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20639, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20746, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2198183) 67108864, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04196, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16059, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16086, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16602, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16663, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16604, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16664, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17884, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17911, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17146, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17216, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18759, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18812, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18760, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18813, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19825, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19876, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17157, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17227, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18772, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18818, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18773, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18819, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19830, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19881, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19962, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19990, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20580, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20638, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20581, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20639, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20776, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02736
end
