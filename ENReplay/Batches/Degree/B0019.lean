module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3430209) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03117, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06773, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08073, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10642, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11487, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10642, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11487, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13972, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14333, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13011, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14502, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15491, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-121885) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03113, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08364, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10418, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10642, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11487, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11015, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13833, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13972, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14333, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11156, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14702, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11799, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15458, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15491, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-121885) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03113, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08364, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10418, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10642, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11487, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11015, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13833, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13972, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14333, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11156, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14702, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11799, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15458, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15491, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5608933) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03111, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09167, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12881, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13011, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14502, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11156, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14702, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11156, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14702, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14773, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15145, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11799, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15458, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15491, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (200315) 8388608, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03141, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06668, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08078, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10425, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11494, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10481, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11538, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13846, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14339, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12836, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14497, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15138, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14734, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15204, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15645, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1341175) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03136, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06779, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08078, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10649, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11494, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10712, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11538, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13978, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14339, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12972, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14497, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15138, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14862, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15204, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15645, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-879207) 16777216, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03132, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08371, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10425, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10649, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11494, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11033, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13846, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13978, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14339, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11135, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15138, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11809, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15645, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2823023) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03129, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08445, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10481, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10712, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11538, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11033, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13846, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13978, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14339, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11216, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14734, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14862, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15204, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11809, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15645, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (828783) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03127, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09111, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12836, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12972, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14497, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v11135, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15138, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11216, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14734, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14862, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15204, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11809, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15645, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-965985) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03157, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06682, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08085, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10439, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11500, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10516, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11545, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12908, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15152, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-965985) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03157, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06682, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08085, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10439, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11500, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10516, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11545, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12908, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15152, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4238675) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03153, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08344, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10439, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10439, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11500, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11002, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11122, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15152, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11793, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5834235) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03150, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08452, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10516, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10516, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11545, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11002, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13853, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11250, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11793, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3067921) 33554432, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03148, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09161, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12908, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12908, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11122, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14688, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15152, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11250, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14844, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11793, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15464, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-642057) 16777216, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03170, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06689, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08090, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10460, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10495, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12915, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14516, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-642057) 16777216, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03170, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06689, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08090, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10460, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10495, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12915, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14516, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows01216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1608877) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03166, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08378, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10460, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10495, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11021, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11163, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11804, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[5, 3, 1, 0, 2, 4], #[3, 2, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1608877) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03166, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08378, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10460, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10495, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11505, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11021, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13860, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11163, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11804, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[5, 3, 1, 0, 2, 4], #[3, 2, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3659123) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03164, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09173, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12915, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12915, ⟨#[2, 0, 4, 3, 1, 5], #[1, 4, 0, 3, 2, 5]⟩), (EN.Certificate.SharedKeys.v14516, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11163, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11163, ⟨#[4, 3, 2, 0, 1, 5], #[3, 4, 2, 1, 0, 5]⟩), (EN.Certificate.SharedKeys.v14745, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14713, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15169, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11804, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15474, ⟨#[5, 3, 1, 0, 2, 4], #[3, 2, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-915957) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03191, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06696, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08094, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10467, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11512, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10523, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11556, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13867, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14355, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12894, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14512, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14709, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15162, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14837, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15215, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15481, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15663, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1385985) 16777216, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03186, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06722, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08094, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10544, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11512, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10565, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11556, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13939, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14355, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12861, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14512, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14741, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15162, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14766, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15215, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15496, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15663, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-375481) 8388608, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03182, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08385, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10467, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10544, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11512, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11040, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13867, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13939, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14355, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11142, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14709, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14741, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15162, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11815, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15481, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15496, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15663, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-8617243) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03179, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08458, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10523, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10565, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11556, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11040, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13867, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13939, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14355, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11223, ⟨#[4, 3, 2, 0, 1, 5], #[3, 4, 2, 1, 0, 5]⟩), (EN.Certificate.SharedKeys.v14837, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14766, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15215, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11815, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15481, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15496, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15663, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-638143) 33554432, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03177, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09118, ⟨#[4, 3, 1, 2, 0, 5], #[4, 2, 3, 1, 0, 5]⟩), (EN.Certificate.SharedKeys.v12894, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12861, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14512, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11142, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14709, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14741, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15162, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11223, ⟨#[4, 3, 2, 0, 1, 5], #[3, 4, 2, 1, 0, 5]⟩), (EN.Certificate.SharedKeys.v14837, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14766, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15215, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11815, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15481, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15496, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15663, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-541681) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03212, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06703, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08101, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10446, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11518, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10502, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11563, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13874, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14361, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12922, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14520, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14695, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15183, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14794, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15233, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15670, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-280465) 33554432, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03207, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06786, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08101, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10628, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11518, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10670, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11563, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14361, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13017, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14520, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14727, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15183, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14819, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15233, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15670, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (2824489) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03203, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08350, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10446, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10628, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11518, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10976, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13874, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14361, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11082, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14695, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14727, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15183, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11776, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15670, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-156873) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03200, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08404, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10502, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10670, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11563, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v10976, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13874, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14361, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11108, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14794, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14819, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15233, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11776, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15670, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3228897) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03198, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09147, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12922, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13017, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14520, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11082, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14695, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14727, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15183, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11108, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14794, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14819, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15233, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11776, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15670, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-502949) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03229, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06710, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08107, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10530, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10530, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13933, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14374, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12830, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14491, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15485, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15677, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5388297) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03225, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06793, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08107, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10719, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10719, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14006, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14374, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12960, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14491, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15506, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15677, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2738699) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03221, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08465, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10530, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10719, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11065, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13933, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14006, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14374, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11196, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11822, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15485, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15506, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15677, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows01232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2738699) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03221, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08465, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10530, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10719, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11577, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11065, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13933, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14006, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14374, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11196, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11822, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15485, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15506, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15677, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-707695) 33554432, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03219, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09088, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12830, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12960, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14491, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v11196, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11196, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14720, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14858, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15197, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11822, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15485, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15506, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15677, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-405505) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03241, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06729, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08118, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14379, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12849, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15683, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-405505) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03241, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06729, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08118, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14379, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12849, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15683, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157567) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03237, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08472, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11071, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14379, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11203, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11827, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15683, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1157567) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03237, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08472, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10572, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11583, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11071, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13946, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14379, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11203, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11827, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15683, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1795691) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03235, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09094, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12849, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12849, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14507, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v11203, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11203, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14759, ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15209, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11827, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15500, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15683, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-460757) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03257, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06735, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08127, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10551, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10551, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13952, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14383, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12868, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14526, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15440, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3503795) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03253, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06799, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08127, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10677, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10677, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14012, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14383, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v12979, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14526, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15446, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1031037) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03249, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08411, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10551, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10677, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10989, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13952, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14012, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14383, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11095, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11782, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15440, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15446, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1031037) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03249, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08411, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10551, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10677, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11588, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10989, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13952, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14012, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14383, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11095, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11782, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15440, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15446, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (259717) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03247, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09105, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v12868, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v12979, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14526, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v11095, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11095, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14752, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v14805, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15226, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11782, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15440, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15446, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1206361) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03269, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06805, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08133, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14389, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13024, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14532, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15694, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1206361) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03269, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06805, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08133, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14389, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13024, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14532, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15694, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (548623) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03265, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08392, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10971, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14389, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11076, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11772, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15694, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (548623) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03265, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08392, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10656, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11595, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10971, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14389, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11076, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11772, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15694, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows01248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1961849) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03263, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09142, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v13024, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13024, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14532, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v11076, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v11076, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[1, 3, 4, 0, 2, 5], #[3, 0, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14780, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15250, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v11772, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[5, 3, 0, 1, 2, 4], #[2, 3, 4, 1, 5, 0]⟩), (EN.Certificate.SharedKeys.v15694, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4289311) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03281, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06811, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08137, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10726, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11606, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10726, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11606, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14051, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14399, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13189, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14539, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15260, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15260, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15509, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4289311) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-649999) 16777216, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03277, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09028, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10726, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10726, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11606, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13389, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14051, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14051, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14399, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15260, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15509, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15509, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-649999) 16777216, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3966047) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03275, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12084, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13189, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13189, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14539, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15260, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14025, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v14880, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15260, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15422, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15509, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15509, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3456499) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03301, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06817, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08141, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10733, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11611, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10738, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11617, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14057, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13195, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14887, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15264, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14906, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15520, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3118189) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03296, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06836, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08141, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10759, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11611, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10766, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11617, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13220, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14913, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15264, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14927, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1840641) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03292, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08935, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10733, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10759, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11611, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13394, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14057, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13874, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14887, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14913, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15264, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15520, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2709673) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03289, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09034, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v10738, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v10766, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11617, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v13394, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14057, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14031, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14906, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v14927, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15520, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140611) 16777216, #[(⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03287, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12089, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13195, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13220, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v13874, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14887, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14913, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15264, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14031, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14906, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v14927, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v15427, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15520, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (148665) 33554432, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03318, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06824, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08147, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10752, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11624, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10752, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11624, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14070, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14409, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13145, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14899, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14899, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15527, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15716, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-128771) 8388608, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03314, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06843, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08147, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10773, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11624, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10773, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v11624, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v14083, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14409, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13208, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14920, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14920, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15540, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15716, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1778699) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03310, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09041, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v10752, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v10773, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v11624, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13401, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14070, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14083, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14409, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14899, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14920, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15527, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15540, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15716, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1778699) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-301321) 67108864, #[(⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03308, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12036, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13145, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13208, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14542, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v14899, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v14920, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v13985, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v14899, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v14920, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15271, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v15434, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15527, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15540, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v15716, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows01264
end
