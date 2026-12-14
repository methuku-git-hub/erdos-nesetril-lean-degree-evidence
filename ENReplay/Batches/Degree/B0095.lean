module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayIndexedTargets
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1167345) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02817, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06436, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07878, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10225, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10737, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13634, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14063, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12599, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13150, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13634, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14063, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14701, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14905, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15137, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15299, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-472391) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02816, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08815, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12599, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13150, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13634, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14063, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13609, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14614, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14701, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14905, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14701, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14905, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15137, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15299, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-472391) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02816, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08815, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10451, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11274, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12599, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13150, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13634, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14063, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13609, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14614, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14701, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14905, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14701, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14905, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15137, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15299, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-635743) 67108864, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05697, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16377, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18792, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0375), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27248, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24600, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27375, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0432), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29867, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (314777) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05696, EN.Certificate.DegreeTransfer.P001.m0434), (EN.Certificate.SharedKeys.v16970, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18679, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18792, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22272, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27197, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27248, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24932, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27337, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27375, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30237, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (314777) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05696, EN.Certificate.DegreeTransfer.P001.m0434), (EN.Certificate.SharedKeys.v16970, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17198, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18679, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18792, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22272, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27197, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27248, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24932, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27337, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27375, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30237, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-25461) 33554432, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05695, EN.Certificate.DegreeTransfer.P001.m0434), (EN.Certificate.SharedKeys.v18165, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22272, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25706, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27197, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27248, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27637, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29821, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29867, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30237, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-25461) 33554432, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05695, EN.Certificate.DegreeTransfer.P001.m0434), (EN.Certificate.SharedKeys.v18165, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19145, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19295, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22272, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22436, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23011, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23119, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25706, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26318, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26385, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27197, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27248, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27637, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29821, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29867, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30237, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (56767) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05694, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24517, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24600, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24932, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v24932, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25018, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27337, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27375, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27637, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27637, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27693, EN.Certificate.DegreeTransfer.P001.m0432), (EN.Certificate.SharedKeys.v28776, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28854, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27967, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28034, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29492, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29583, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29821, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29867, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30068, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30159, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30237, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30273, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1425247) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07884, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10062, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11267, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13157, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14069, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13207, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14128, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14609, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14898, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14973, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15306, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1126167) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02838, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06443, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07884, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10444, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11267, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13641, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14069, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12663, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13207, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13681, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14128, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14694, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14898, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15144, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15306, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-969621) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02837, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06604, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10232, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12606, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13157, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13641, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14069, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13681, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14128, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14793, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14973, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15144, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15306, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-292395) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02836, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08682, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10062, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10444, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11267, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12606, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13157, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13641, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14069, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13502, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14609, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14694, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14898, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14793, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14973, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15144, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15306, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-542699) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02835, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08850, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12663, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13207, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13681, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14128, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13502, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14609, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14694, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14898, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14793, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14973, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15144, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15306, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-648025) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17199, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18344, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19294, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22437, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23120, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22446, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23130, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25727, EN.Certificate.DegreeTransfer.P001.m0436), (EN.Certificate.SharedKeys.v26384, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26396, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27249, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24602, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0437), (EN.Certificate.SharedKeys.v25028, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0438), (EN.Certificate.SharedKeys.v27692, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28033, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28855, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29584, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27703, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28866, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28045, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29596, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29868, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30160, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30172, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-309805) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05703, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16971, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17199, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19144, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19294, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23012, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23120, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22283, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22446, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23023, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23130, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26317, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26384, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27198, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27249, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24934, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0437), (EN.Certificate.SharedKeys.v27339, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0438), (EN.Certificate.SharedKeys.v27966, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28033, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29493, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29584, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28788, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28866, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29505, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29596, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30069, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30160, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30238, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (265757) 16777216, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05702, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16980, EN.Certificate.DegreeTransfer.P001.m0415), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18680, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v22273, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22437, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23012, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23120, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23023, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23130, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26338, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26396, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27198, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27249, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24944, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25028, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27339, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0438), (EN.Certificate.SharedKeys.v28777, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28855, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29493, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29584, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27988, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28045, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29505, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29596, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30081, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30172, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30238, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-147445) 8388608, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05701, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18156, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18344, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19144, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19294, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22273, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22437, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23012, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23120, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25697, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25727, EN.Certificate.DegreeTransfer.P001.m0436), (EN.Certificate.SharedKeys.v26317, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26384, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26338, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26396, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27198, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27249, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27636, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27692, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27966, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28033, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28777, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28855, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29493, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29584, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29822, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29868, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30069, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30160, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30081, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30172, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30238, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-548121) 67108864, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05700, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18173, EN.Certificate.DegreeTransfer.P001.m0427), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22283, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22446, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19310, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23023, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23130, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25697, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25727, EN.Certificate.DegreeTransfer.P001.m0436), (EN.Certificate.SharedKeys.v26317, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26384, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26338, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26396, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27198, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27249, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27656, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27703, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28788, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28866, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27988, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28045, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29505, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29596, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29822, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29868, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30069, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30160, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30081, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30172, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30238, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (76979) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05699, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24519, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24602, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24934, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0437), (EN.Certificate.SharedKeys.v24944, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25028, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27339, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0438), (EN.Certificate.SharedKeys.v27636, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27692, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27966, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28033, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28777, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28855, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29493, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29584, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27656, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27703, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28788, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28866, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27988, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28045, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29505, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29596, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29822, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29868, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30069, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30160, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30081, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30172, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30238, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30274, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-1006261) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10083, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11280, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13163, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14075, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13201, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14121, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14614, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14912, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14966, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15313, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (60053) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02859, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06450, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10458, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11280, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13648, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14075, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12656, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13201, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13674, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14121, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14708, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14912, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15151, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15313, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-590525) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02858, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06597, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10239, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12613, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13163, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13648, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14075, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13674, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14121, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14733, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14966, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15151, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15313, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-281439) 33554432, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02857, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08822, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10083, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10458, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11280, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12613, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13163, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13648, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14075, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13509, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14614, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14708, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14912, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14733, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14966, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15151, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15313, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-132013) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02856, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08689, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12656, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13201, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10633, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13674, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14121, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13509, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14614, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14708, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14912, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14733, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14966, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15151, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15313, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-821763) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19296, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22438, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23121, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22445, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23129, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0439), (EN.Certificate.SharedKeys.v26386, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26395, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27250, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24603, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25020, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v25027, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27377, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27695, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28036, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28856, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29585, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27702, EN.Certificate.DegreeTransfer.P001.m0432), (EN.Certificate.SharedKeys.v28865, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28044, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29595, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29869, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30161, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30171, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (431965) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05710, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16972, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19146, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19296, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23013, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23121, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22282, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22445, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23022, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23129, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26319, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26386, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27199, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27250, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24935, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25020, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27340, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27377, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27969, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28036, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29494, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29585, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28787, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28865, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29504, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29595, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30070, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30161, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30239, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-190777) 33554432, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05709, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16979, EN.Certificate.DegreeTransfer.P001.m0415), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18681, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v22274, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22438, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23013, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23121, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23022, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23129, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26328, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26395, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27199, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27250, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24943, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25027, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27340, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27377, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v28778, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28856, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29494, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29585, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27977, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28044, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29504, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29595, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30080, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30171, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30239, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (224185) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05708, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18166, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19146, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19296, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22274, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22438, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23013, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23121, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25698, EN.Certificate.DegreeTransfer.P001.m0440), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0439), (EN.Certificate.SharedKeys.v26319, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26386, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26328, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26395, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27199, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27250, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27639, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27695, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27969, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28036, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28778, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28856, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29494, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29585, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29823, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29869, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30070, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30161, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30080, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30171, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30239, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (98963) 16777216, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05707, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18157, EN.Certificate.DegreeTransfer.P001.m0427), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22282, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22445, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19154, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23022, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23129, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25698, EN.Certificate.DegreeTransfer.P001.m0440), (EN.Certificate.SharedKeys.v25728, EN.Certificate.DegreeTransfer.P001.m0439), (EN.Certificate.SharedKeys.v26319, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26386, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26328, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26395, EN.Certificate.DegreeTransfer.P001.m0431), (EN.Certificate.SharedKeys.v27199, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27250, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27646, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27702, EN.Certificate.DegreeTransfer.P001.m0432), (EN.Certificate.SharedKeys.v28787, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28865, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27977, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28044, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29504, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29595, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29823, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29869, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30070, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30161, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30080, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30171, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30239, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (1130547) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05706, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24520, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24603, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24935, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25020, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v24943, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25027, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27340, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27377, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27639, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27695, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27969, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28036, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28778, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28856, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29494, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29585, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27646, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27702, EN.Certificate.DegreeTransfer.P001.m0432), (EN.Certificate.SharedKeys.v28787, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28865, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27977, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28044, EN.Certificate.DegreeTransfer.P001.m0433), (EN.Certificate.SharedKeys.v29504, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29595, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29823, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29869, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30070, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30161, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30080, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30171, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30239, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30275, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-709355) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22439, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23122, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18355, EN.Certificate.DegreeTransfer.P001.m0375), (EN.Certificate.SharedKeys.v22447, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23131, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25729, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26387, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26397, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27251, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24601, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v25026, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27694, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28035, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28857, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29586, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27704, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28867, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28046, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29597, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29870, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30162, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30173, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (8215) 4194304, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05717, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16973, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23014, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23122, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22284, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22447, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23024, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23131, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26320, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26387, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27200, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27251, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24933, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27338, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27968, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28035, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29495, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29586, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28789, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28867, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29506, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29597, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30071, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30162, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30240, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (183227) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05716, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16981, EN.Certificate.DegreeTransfer.P001.m0415), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18682, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v22275, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22439, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23014, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23122, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23024, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23131, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26339, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26397, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27200, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27251, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24942, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25026, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27338, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v28779, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28857, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29495, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29586, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27987, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28046, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29506, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29597, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30082, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30173, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30240, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-376795) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05715, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18167, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19147, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19297, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22275, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22439, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23014, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23122, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25707, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25729, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26320, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26387, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26339, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26397, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27200, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27251, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27638, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27694, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27968, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28035, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28779, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28857, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29495, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29586, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29824, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29870, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30071, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30162, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30082, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30173, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30240, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-424977) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05714, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18174, EN.Certificate.DegreeTransfer.P001.m0427), (EN.Certificate.SharedKeys.v18355, EN.Certificate.DegreeTransfer.P001.m0375), (EN.Certificate.SharedKeys.v22284, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22447, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19311, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23024, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23131, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25707, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25729, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26320, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26387, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26339, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26397, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27200, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27251, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27655, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27704, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28789, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28867, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27987, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28046, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29506, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29597, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29824, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29870, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30071, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30162, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30082, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30173, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30240, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (118589) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05713, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24518, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24601, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24933, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25019, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v24942, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25026, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27338, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27376, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27638, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27694, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27968, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28035, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28779, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28857, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29495, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29586, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27655, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27704, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28789, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28867, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27987, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28046, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29506, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29597, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29824, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29870, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30071, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30162, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30082, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30173, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30240, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30276, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-438319) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02881, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07897, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07935, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10765, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10090, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13169, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14082, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13213, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11366, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14135, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14926, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15001, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15344, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (522993) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02880, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06415, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07897, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10224, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10765, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10423, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13633, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14082, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12654, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13213, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13686, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14135, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14707, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14926, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15182, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15344, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (39293) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02879, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06485, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07935, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10224, EN.Certificate.DegreeTransfer.P000.m0093), (EN.Certificate.SharedKeys.v10765, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12620, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13169, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13633, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14082, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10507, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11366, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13686, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14135, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14800, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15001, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15182, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15344, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (138321) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02878, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08829, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10090, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10423, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11287, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12620, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13169, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13633, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14082, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13615, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14707, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14926, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14800, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15001, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15182, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15344, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (3281) 2097152, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02877, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08857, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12654, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13213, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10507, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11366, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13686, EN.Certificate.DegreeTransfer.P000.m0094), (EN.Certificate.SharedKeys.v14135, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13615, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14707, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14926, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14800, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15001, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15182, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15344, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (145685) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16381, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17202, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17209, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18797, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22440, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23123, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P001.m0375), (EN.Certificate.SharedKeys.v22448, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19312, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23132, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26389, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26401, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27256, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24604, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25021, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v25029, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27378, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27696, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28038, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28861, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29591, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27707, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28871, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28050, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29602, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29874, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30167, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30178, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-460149) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05724, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16974, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17202, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18683, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18797, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19148, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23015, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23123, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22285, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22448, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23025, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23132, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26322, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26389, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27205, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27256, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24936, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25021, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27341, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27378, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27971, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28038, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29500, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29591, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28793, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28871, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29511, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29602, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30076, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30167, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30246, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (600947) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05723, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16982, EN.Certificate.DegreeTransfer.P001.m0415), (EN.Certificate.SharedKeys.v17209, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18683, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18797, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v22276, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22440, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23015, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23123, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19312, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23025, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23132, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26341, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26401, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27205, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27256, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24945, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25029, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27341, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27378, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v28783, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28861, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29500, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29591, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27990, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28050, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29511, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29602, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30087, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30178, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30246, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-288001) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05722, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18170, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19148, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19298, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22276, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22440, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23015, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23123, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25712, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26322, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26389, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26341, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26401, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27205, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27256, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27640, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27696, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27971, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28038, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28783, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28861, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29500, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29591, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29828, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29874, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30076, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30167, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30087, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30178, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30246, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (91425) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05721, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18177, EN.Certificate.DegreeTransfer.P001.m0427), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P001.m0375), (EN.Certificate.SharedKeys.v22285, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22448, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19165, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19312, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23025, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23132, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25712, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0430), (EN.Certificate.SharedKeys.v26322, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26389, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26341, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26401, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27205, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27256, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27657, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27707, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28793, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28871, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27990, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28050, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29511, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29602, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29828, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29874, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30076, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30167, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30087, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30178, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30246, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (1069561) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05720, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24521, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24604, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24936, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25021, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v24945, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25029, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27341, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27378, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27640, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27696, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27971, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28038, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28783, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28861, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29500, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29591, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27657, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27707, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28793, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28871, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27990, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28050, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29511, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29602, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29828, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29874, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30076, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30167, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30087, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30178, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30246, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30282, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-390105) 33554432, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10097, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11293, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13175, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14088, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13226, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14163, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14933, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15015, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15351, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-794629) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02901, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06422, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10437, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11293, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13647, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14088, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12597, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13226, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13714, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14163, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14700, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14933, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15189, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15351, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-271211) 16777216, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02900, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06611, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10238, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12627, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13175, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13647, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14088, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13714, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14163, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14825, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15015, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15189, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15351, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-832179) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02899, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08836, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10097, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10437, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11293, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12627, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13175, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13647, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14088, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13556, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14700, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14933, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14825, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15015, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15189, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15351, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-754169) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02898, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08738, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10130, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12597, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13226, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11387, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13714, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14163, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13556, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14621, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14700, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14933, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14825, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v15015, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15189, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15351, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-1247685) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P001.m0367), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19299, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22441, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23124, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22450, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23136, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26390, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26403, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27257, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24605, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v25022, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v25032, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27379, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27697, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v28039, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28862, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29592, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27709, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28873, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v28052, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29604, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29875, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30168, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30180, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (32407) 8388608, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P001.m0399), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P001.m0368), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v19150, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19299, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v23017, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23124, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v22287, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22450, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v23029, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23136, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26323, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26390, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v27206, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27257, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24938, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25022, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v27343, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27379, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27972, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28039, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v29501, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29592, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v28795, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28873, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v29513, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29604, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30077, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30168, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30247, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (14875) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05730, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v16985, EN.Certificate.DegreeTransfer.P001.m0415), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P001.m0369), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P001.m0400), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P001.m0370), (EN.Certificate.SharedKeys.v22277, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22441, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23017, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23124, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23029, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23136, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v26345, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26403, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27206, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27257, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v24948, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25032, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27343, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27379, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v28784, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28862, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29501, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29592, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27994, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28052, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29513, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29604, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v30089, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30180, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30247, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-186003) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05729, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18171, EN.Certificate.DegreeTransfer.P001.m0423), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P001.m0371), (EN.Certificate.SharedKeys.v19150, EN.Certificate.DegreeTransfer.P001.m0401), (EN.Certificate.SharedKeys.v19299, EN.Certificate.DegreeTransfer.P001.m0372), (EN.Certificate.SharedKeys.v22277, EN.Certificate.DegreeTransfer.P001.m0416), (EN.Certificate.SharedKeys.v22441, EN.Certificate.DegreeTransfer.P001.m0373), (EN.Certificate.SharedKeys.v23017, EN.Certificate.DegreeTransfer.P001.m0402), (EN.Certificate.SharedKeys.v23124, EN.Certificate.DegreeTransfer.P001.m0374), (EN.Certificate.SharedKeys.v25710, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26323, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26390, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26345, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26403, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27206, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27257, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27641, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27697, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27972, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28039, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28784, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28862, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29501, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29592, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v29829, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29875, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30077, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30168, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30089, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30180, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30247, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-185669) 33554432, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P001.m0427), (EN.Certificate.SharedKeys.v18356, EN.Certificate.DegreeTransfer.P001.m0435), (EN.Certificate.SharedKeys.v22287, EN.Certificate.DegreeTransfer.P001.m0403), (EN.Certificate.SharedKeys.v22450, EN.Certificate.DegreeTransfer.P001.m0376), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P001.m0417), (EN.Certificate.SharedKeys.v19315, EN.Certificate.DegreeTransfer.P001.m0377), (EN.Certificate.SharedKeys.v23029, EN.Certificate.DegreeTransfer.P001.m0404), (EN.Certificate.SharedKeys.v23136, EN.Certificate.DegreeTransfer.P001.m0378), (EN.Certificate.SharedKeys.v25710, EN.Certificate.DegreeTransfer.P001.m0424), (EN.Certificate.SharedKeys.v25730, EN.Certificate.DegreeTransfer.P001.m0379), (EN.Certificate.SharedKeys.v26323, EN.Certificate.DegreeTransfer.P001.m0405), (EN.Certificate.SharedKeys.v26390, EN.Certificate.DegreeTransfer.P001.m0380), (EN.Certificate.SharedKeys.v26345, EN.Certificate.DegreeTransfer.P001.m0418), (EN.Certificate.SharedKeys.v26403, EN.Certificate.DegreeTransfer.P001.m0381), (EN.Certificate.SharedKeys.v27206, EN.Certificate.DegreeTransfer.P001.m0406), (EN.Certificate.SharedKeys.v27257, EN.Certificate.DegreeTransfer.P001.m0382), (EN.Certificate.SharedKeys.v27661, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27709, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28795, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28873, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27994, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28052, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29513, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29604, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29829, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29875, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30077, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30168, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30089, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30180, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30247, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1435301) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05727, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v24522, EN.Certificate.DegreeTransfer.P001.m0429), (EN.Certificate.SharedKeys.v24605, EN.Certificate.DegreeTransfer.P001.m0383), (EN.Certificate.SharedKeys.v24938, EN.Certificate.DegreeTransfer.P001.m0407), (EN.Certificate.SharedKeys.v25022, EN.Certificate.DegreeTransfer.P001.m0384), (EN.Certificate.SharedKeys.v24948, EN.Certificate.DegreeTransfer.P001.m0419), (EN.Certificate.SharedKeys.v25032, EN.Certificate.DegreeTransfer.P001.m0385), (EN.Certificate.SharedKeys.v27343, EN.Certificate.DegreeTransfer.P001.m0408), (EN.Certificate.SharedKeys.v27379, EN.Certificate.DegreeTransfer.P001.m0386), (EN.Certificate.SharedKeys.v27641, EN.Certificate.DegreeTransfer.P001.m0425), (EN.Certificate.SharedKeys.v27697, EN.Certificate.DegreeTransfer.P001.m0387), (EN.Certificate.SharedKeys.v27972, EN.Certificate.DegreeTransfer.P001.m0409), (EN.Certificate.SharedKeys.v28039, EN.Certificate.DegreeTransfer.P001.m0388), (EN.Certificate.SharedKeys.v28784, EN.Certificate.DegreeTransfer.P001.m0420), (EN.Certificate.SharedKeys.v28862, EN.Certificate.DegreeTransfer.P001.m0389), (EN.Certificate.SharedKeys.v29501, EN.Certificate.DegreeTransfer.P001.m0410), (EN.Certificate.SharedKeys.v29592, EN.Certificate.DegreeTransfer.P001.m0390), (EN.Certificate.SharedKeys.v27661, EN.Certificate.DegreeTransfer.P001.m0428), (EN.Certificate.SharedKeys.v27709, EN.Certificate.DegreeTransfer.P001.m0391), (EN.Certificate.SharedKeys.v28795, EN.Certificate.DegreeTransfer.P001.m0411), (EN.Certificate.SharedKeys.v28873, EN.Certificate.DegreeTransfer.P001.m0392), (EN.Certificate.SharedKeys.v27994, EN.Certificate.DegreeTransfer.P001.m0421), (EN.Certificate.SharedKeys.v28052, EN.Certificate.DegreeTransfer.P001.m0393), (EN.Certificate.SharedKeys.v29513, EN.Certificate.DegreeTransfer.P001.m0412), (EN.Certificate.SharedKeys.v29604, EN.Certificate.DegreeTransfer.P001.m0394), (EN.Certificate.SharedKeys.v29829, EN.Certificate.DegreeTransfer.P001.m0426), (EN.Certificate.SharedKeys.v29875, EN.Certificate.DegreeTransfer.P001.m0395), (EN.Certificate.SharedKeys.v30077, EN.Certificate.DegreeTransfer.P001.m0413), (EN.Certificate.SharedKeys.v30168, EN.Certificate.DegreeTransfer.P001.m0396), (EN.Certificate.SharedKeys.v30089, EN.Certificate.DegreeTransfer.P001.m0422), (EN.Certificate.SharedKeys.v30180, EN.Certificate.DegreeTransfer.P001.m0397), (EN.Certificate.SharedKeys.v30247, EN.Certificate.DegreeTransfer.P001.m0414), (EN.Certificate.SharedKeys.v30283, EN.Certificate.DegreeTransfer.P001.m0398)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2678109) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02923, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05739, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07910, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07942, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10793, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10104, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11300, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13182, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14101, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10137, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13219, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11380, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14149, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14633, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14954, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15008, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15358, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4191469) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02922, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06457, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07910, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10245, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10793, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10465, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11300, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13654, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14101, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12670, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13219, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13700, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14149, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14718, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14954, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15196, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15358, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-700325) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02921, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06527, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07942, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10245, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10793, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12631, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13182, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13654, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14101, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10598, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11380, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13700, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14149, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14804, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15008, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15196, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15358, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-862391) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02920, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08731, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10104, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10465, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11300, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12631, EN.Certificate.DegreeTransfer.P000.m0095), (EN.Certificate.SharedKeys.v13182, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13654, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14101, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13549, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14633, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14718, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14954, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14804, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15008, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15196, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15358, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1227859) 33554432, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02919, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08864, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10137, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12670, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13219, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10598, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11380, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13700, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14149, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13549, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14633, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14718, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14954, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14804, EN.Certificate.DegreeTransfer.P000.m0096), (EN.Certificate.SharedKeys.v15008, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15196, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15358, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06128
end
