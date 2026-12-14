module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-287937) 4194304, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01695, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07438, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10929, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11115, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11525, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10956, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11577, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11761, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11822, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (22710315) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04324, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04453, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-37987961705127531605050720047514389) 769798574096995499270493975309451264, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01717, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v04366, EN.Certificate.DegreeTransfer.P002.m0852), (EN.Certificate.SharedKeys.v04453, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (7781923) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P002.m0866), (EN.Certificate.SharedKeys.v07413, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0867), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (7781923) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P002.m0866), (EN.Certificate.SharedKeys.v07413, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11122, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11203, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11532, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0867), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2466404437098093080139438546333345901) 13856374333745918986868891555570122752, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01711, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07445, EN.Certificate.DegreeTransfer.P002.m0868), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P002.m0856), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v10939, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11128, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11538, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0867), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11827, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0851)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-346115107746142233155762061906108457) 13856374333745918986868891555570122752, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01733, EN.Certificate.DegreeTransfer.P002.m0869), (EN.Certificate.SharedKeys.v04336, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04458, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08085, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-838147) 33554432, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01733, EN.Certificate.DegreeTransfer.P002.m0869), (EN.Certificate.SharedKeys.v04336, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04458, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08085, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P002.m0851)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (819919699906716303970104495730272697) 6928187166872959493434445777785061376, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01730, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07420, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07730, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08085, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0871), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P002.m0851)]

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-367311) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01727, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07451, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10962, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P002.m0851)]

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-367311) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01727, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v07451, EN.Certificate.DegreeTransfer.P002.m0864), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P002.m0854), (EN.Certificate.SharedKeys.v08118, EN.Certificate.DegreeTransfer.P002.m0841), (EN.Certificate.SharedKeys.v10933, EN.Certificate.DegreeTransfer.P002.m0870), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11135, EN.Certificate.DegreeTransfer.P002.m0855), (EN.Certificate.SharedKeys.v11545, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10962, EN.Certificate.DegreeTransfer.P002.m0865), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11583, EN.Certificate.DegreeTransfer.P002.m0849), (EN.Certificate.SharedKeys.v11764, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11809, EN.Certificate.DegreeTransfer.P002.m0859), (EN.Certificate.SharedKeys.v11894, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (771271165800826293324779805911) 5070602400912917605986812821504, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01745, EN.Certificate.DegreeTransfer.P002.m0872), (EN.Certificate.SharedKeys.v04342, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04462, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0873), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08123, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (10207691) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01745, EN.Certificate.DegreeTransfer.P002.m0872), (EN.Certificate.SharedKeys.v04342, EN.Certificate.DegreeTransfer.P002.m0836), (EN.Certificate.SharedKeys.v04462, EN.Certificate.DegreeTransfer.P002.m0837), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P002.m0840), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0873), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v08123, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (12096054328510274262484491205757) 141976867225561692967630759002112, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01741, EN.Certificate.DegreeTransfer.P002.m0872), (EN.Certificate.SharedKeys.v07425, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10946, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0875), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11769, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (5717493) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01741, EN.Certificate.DegreeTransfer.P002.m0872), (EN.Certificate.SharedKeys.v07425, EN.Certificate.DegreeTransfer.P002.m0860), (EN.Certificate.SharedKeys.v07736, EN.Certificate.DegreeTransfer.P002.m0838), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P002.m0853), (EN.Certificate.SharedKeys.v08094, EN.Certificate.DegreeTransfer.P002.m0839), (EN.Certificate.SharedKeys.v10946, EN.Certificate.DegreeTransfer.P002.m0861), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0842), (EN.Certificate.SharedKeys.v11142, EN.Certificate.DegreeTransfer.P002.m0875), (EN.Certificate.SharedKeys.v11551, EN.Certificate.DegreeTransfer.P002.m0843), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v11769, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-32136450360114717157016635583043) 141976867225561692967630759002112, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01739, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v07457, EN.Certificate.DegreeTransfer.P002.m0868), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0844), (EN.Certificate.SharedKeys.v07808, EN.Certificate.DegreeTransfer.P002.m0877), (EN.Certificate.SharedKeys.v08123, EN.Certificate.DegreeTransfer.P002.m0845), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0862), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0846), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0857), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0847), (EN.Certificate.SharedKeys.v10949, EN.Certificate.DegreeTransfer.P002.m0878), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P002.m0848), (EN.Certificate.SharedKeys.v11149, EN.Certificate.DegreeTransfer.P002.m0858), (EN.Certificate.SharedKeys.v11556, EN.Certificate.DegreeTransfer.P002.m0874), (EN.Certificate.SharedKeys.v11769, EN.Certificate.DegreeTransfer.P002.m0863), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0850), (EN.Certificate.SharedKeys.v11815, EN.Certificate.DegreeTransfer.P002.m0876), (EN.Certificate.SharedKeys.v11899, EN.Certificate.DegreeTransfer.P002.m0851)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-411247) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01755, EN.Certificate.DegreeTransfer.P002.m0879), (EN.Certificate.SharedKeys.v04372, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04466, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-411247) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01755, EN.Certificate.DegreeTransfer.P002.m0879), (EN.Certificate.SharedKeys.v04372, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04466, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01752, EN.Certificate.DegreeTransfer.P002.m0896), (EN.Certificate.SharedKeys.v07474, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01752, EN.Certificate.DegreeTransfer.P002.m0896), (EN.Certificate.SharedKeys.v07474, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01752, EN.Certificate.DegreeTransfer.P002.m0896), (EN.Certificate.SharedKeys.v07474, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08137, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10971, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11606, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11772, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11832, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11904, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (2149935) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01770, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04377, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04469, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08141, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-3431) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01766, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04388, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04469, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07892, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08141, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (670267) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01763, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07479, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07892, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08141, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-261487) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01760, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07485, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10983, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-261487) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01760, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07485, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v07898, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08147, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10976, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11617, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10983, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11288, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11624, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11776, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11841, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11847, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11912, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (658147) 33554432, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04394, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04474, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2149015) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01782, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04436, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04474, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1492137) 33554432, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07497, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08022, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-2313157) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07528, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-2313157) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01776, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07528, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08041, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v10995, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11421, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11680, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11047, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11395, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11455, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11732, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11787, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11859, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11882, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11923, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-568061) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04400, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04479, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P002.m0895)]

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

end EN.Certificate.ReplayDegreeRows.Rows00720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-672263) 16777216, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01798, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v04442, EN.Certificate.DegreeTransfer.P002.m0905), (EN.Certificate.SharedKeys.v04479, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-722913) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P002.m0912), (EN.Certificate.SharedKeys.v07503, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-722913) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P002.m0912), (EN.Certificate.SharedKeys.v07503, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08028, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11002, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11347, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11428, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11687, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-8208105) 67108864, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01792, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07535, EN.Certificate.DegreeTransfer.P002.m0913), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P002.m0907), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11008, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11434, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11693, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11793, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11864, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11888, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11928, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-850495) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01814, EN.Certificate.DegreeTransfer.P002.m0879), (EN.Certificate.SharedKeys.v04412, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04484, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08175, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-850495) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01814, EN.Certificate.DegreeTransfer.P002.m0879), (EN.Certificate.SharedKeys.v04412, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04484, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08175, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (22183) 2097152, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01811, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07510, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08175, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1020263) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01808, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07541, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11053, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1020263) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01808, EN.Certificate.DegreeTransfer.P002.m0909), (EN.Certificate.SharedKeys.v07541, EN.Certificate.DegreeTransfer.P002.m0910), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08001, EN.Certificate.DegreeTransfer.P002.m0906), (EN.Certificate.SharedKeys.v08208, EN.Certificate.DegreeTransfer.P002.m0885), (EN.Certificate.SharedKeys.v11015, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P002.m0900), (EN.Certificate.SharedKeys.v11700, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11053, EN.Certificate.DegreeTransfer.P002.m0911), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11408, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11738, EN.Certificate.DegreeTransfer.P002.m0893), (EN.Certificate.SharedKeys.v11799, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11869, EN.Certificate.DegreeTransfer.P002.m0904), (EN.Certificate.SharedKeys.v11933, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-521091) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01826, EN.Certificate.DegreeTransfer.P002.m0914), (EN.Certificate.SharedKeys.v04418, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04488, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0915), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08213, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0916), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-521091) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01826, EN.Certificate.DegreeTransfer.P002.m0914), (EN.Certificate.SharedKeys.v04418, EN.Certificate.DegreeTransfer.P002.m0880), (EN.Certificate.SharedKeys.v04488, EN.Certificate.DegreeTransfer.P002.m0881), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P002.m0884), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0915), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08213, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0916), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (127961) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01822, EN.Certificate.DegreeTransfer.P002.m0914), (EN.Certificate.SharedKeys.v07515, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11021, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0917), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0918), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (127961) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01822, EN.Certificate.DegreeTransfer.P002.m0914), (EN.Certificate.SharedKeys.v07515, EN.Certificate.DegreeTransfer.P002.m0897), (EN.Certificate.SharedKeys.v07936, EN.Certificate.DegreeTransfer.P002.m0882), (EN.Certificate.SharedKeys.v07994, EN.Certificate.DegreeTransfer.P002.m0898), (EN.Certificate.SharedKeys.v08184, EN.Certificate.DegreeTransfer.P002.m0883), (EN.Certificate.SharedKeys.v11021, EN.Certificate.DegreeTransfer.P002.m0899), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0886), (EN.Certificate.SharedKeys.v11367, EN.Certificate.DegreeTransfer.P002.m0917), (EN.Certificate.SharedKeys.v11706, EN.Certificate.DegreeTransfer.P002.m0887), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0918), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P002.m0895)]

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

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-4091339) 33554432, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01820, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v07547, EN.Certificate.DegreeTransfer.P002.m0913), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0888), (EN.Certificate.SharedKeys.v08008, EN.Certificate.DegreeTransfer.P002.m0919), (EN.Certificate.SharedKeys.v08213, EN.Certificate.DegreeTransfer.P002.m0889), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P002.m0901), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0890), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0902), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0891), (EN.Certificate.SharedKeys.v11026, EN.Certificate.DegreeTransfer.P002.m0920), (EN.Certificate.SharedKeys.v11401, EN.Certificate.DegreeTransfer.P002.m0892), (EN.Certificate.SharedKeys.v11374, EN.Certificate.DegreeTransfer.P002.m0908), (EN.Certificate.SharedKeys.v11711, EN.Certificate.DegreeTransfer.P002.m0916), (EN.Certificate.SharedKeys.v11804, EN.Certificate.DegreeTransfer.P002.m0903), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0894), (EN.Certificate.SharedKeys.v11875, EN.Certificate.DegreeTransfer.P002.m0918), (EN.Certificate.SharedKeys.v11938, EN.Certificate.DegreeTransfer.P002.m0895)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-83707) 4194304, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00400, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01843, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02427, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2160269) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00412, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00944, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02362, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02427, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00403, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01239, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02362, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00403, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01239, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02362, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02927, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03219, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03465, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-892653) 16777216, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01843, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04492, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12319, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-3638729) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01839, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04751, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06069, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07129, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07129, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11943, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (140501) 8388608, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01835, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05171, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07129, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11943, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (140501) 8388608, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01835, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05171, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07129, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08656, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09088, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11943, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12019, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-5078481) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01833, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06051, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12319, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12372, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12671, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12796, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13319, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (4493829) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01859, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04497, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06081, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12292, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v12395, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0954), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1202027) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01855, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04770, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06081, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07149, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07149, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11948, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07257, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12395, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (71567) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01851, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05178, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07149, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08544, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11948, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (71567) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01851, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05178, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06221, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07149, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08670, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08544, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09099, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11948, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12030, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-4124773) 33554432, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01849, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05987, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12292, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v07257, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12395, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09567, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0954), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12703, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12806, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13325, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-310227) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00330, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01879, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02568, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02644, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-487107) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00349, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00907, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01484, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02309, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02440, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-529029) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00339, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01142, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01484, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02309, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02568, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2122719) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00333, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01184, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02066, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02309, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02644, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02946, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03127, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03373, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00752
end
