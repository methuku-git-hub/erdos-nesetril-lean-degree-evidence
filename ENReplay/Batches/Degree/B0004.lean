module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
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
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00823 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (1924023) 67108864, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00824, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04706, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04795, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05019, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05311, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05421, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05588, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06263, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06515, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07044, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07162, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07445, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07535, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07601, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07685, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07848, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08048, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-4155515) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00262, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00854, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01266, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01927, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02191, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01403, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02196, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02766, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1684803) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00266, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00849, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01266, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01394, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02191, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01932, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02196, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02754, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (5716117) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00257, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01062, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01932, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01403, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02196, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02542, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02754, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02766, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-22613215) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00259, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01058, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01394, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01927, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02191, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02542, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02754, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02766, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03080, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2084372095689225907902062717047813) 3833375415090165710126030493057024, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00854, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03823, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04043, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04109, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04613, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04802, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05325, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05609, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04822, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05637, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07182, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-403980962310521566178194491437143) 3833375415090165710126030493057024, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00849, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03893, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04043, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04525, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04613, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05030, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05325, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06291, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05051, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06326, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07462, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-3070749) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00845, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03935, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04109, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04525, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04613, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05435, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05609, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06291, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05459, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05637, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06326, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (5810885) 33554432, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00842, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04720, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04802, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05030, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05325, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05435, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05609, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06291, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06543, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07064, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07182, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07462, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (3008583) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00840, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04732, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04822, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05051, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05353, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05459, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05637, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06326, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06578, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07064, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07182, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07462, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07552, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07616, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08054, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00027, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00017, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4265115) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 3]⟩, -1), (⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00015, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00231, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00405, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00472, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00577, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-185343) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 2]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00029, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00115, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00271, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00405, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00577, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-315033) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00019, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00163, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00271, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00472, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00577, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-34541) 8388608, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00231, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00871, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01248, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01908, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01424, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02254, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows00256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-519383) 33554432, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00241, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00812, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01248, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01969, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02254, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (4107581) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00226, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01007, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01969, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01424, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02254, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-6066445) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00228, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01079, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01375, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v01908, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02155, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03061, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1240083951441832689294384210317) 5070602400912917605986812821504, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00871, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03829, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04062, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04116, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04631, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04834, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04834, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-356419) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00867, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03882, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04062, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04538, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04631, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07469, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (2760359) 33554432, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00864, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03949, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04116, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04538, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04631, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07623, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (2975029) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00861, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04739, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04834, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07091, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07469, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07623, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (2975029) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00861, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04739, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04834, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05044, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05388, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06648, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07091, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07469, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07559, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07623, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1521411) 33554432, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00081, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00299, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00534, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00687, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1966985) 67108864, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00087, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00285, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00534, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00582, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00687, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-339331) 8388608, #[(⟨3, 7, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00079, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00453, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00582, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00687, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-523879) 16777216, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00299, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00887, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01457, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02287, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02431, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (143) 524288, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01114, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01457, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02043, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02287, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (92789) 16777216, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00292, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01177, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02043, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02287, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02732, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (2071) 2097152, #[(⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00290, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01964, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02431, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02559, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02732, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03104, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03350, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-1535043) 33554432, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00887, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03834, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04127, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04150, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04642, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1536337) 33554432, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00883, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03967, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04127, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04560, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04642, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (537155) 16777216, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00880, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03998, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04150, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04560, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04642, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (1600461) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00877, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04782, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (1600461) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00877, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04782, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05490, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06655, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06855, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07325, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07711, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07949, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08067, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08157, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-2493457) 33554432, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00110, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00324, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00570, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00570, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00713, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00379, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00570, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00641, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00713, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00379, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00570, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00641, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00713, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (393225) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00324, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00900, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02303, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02457, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00320, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01135, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02060, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02303, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00320, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01135, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01477, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02060, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02303, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1180853) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00318, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01982, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02457, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02601, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03121, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03367, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-9626123) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00900, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03839, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04132, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04132, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04647, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04863, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04863, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (11495) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00896, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v03973, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04132, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04566, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04647, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (11495) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00896, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v03973, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04132, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04566, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04647, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-81063) 4194304, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00893, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04789, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04863, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07221, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-81063) 4194304, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00893, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04789, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04863, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05504, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06662, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06862, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07221, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07331, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07717, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08073, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08163, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-389983) 33554432, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00358, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01494, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02319, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02445, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02954, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (105829) 4194304, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00354, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01156, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01494, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02080, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02319, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1065201) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00351, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01198, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02080, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02319, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02656, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02954, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (261907) 16777216, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00349, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01874, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02445, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02580, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02656, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02954, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03141, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03387, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-13431619) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03843, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04138, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04161, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04652, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04858, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05747, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (567485) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00914, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03979, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04138, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04571, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04652, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-5573047) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00910, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04004, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04161, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04571, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04652, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05546, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05747, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05588, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (1114817) 33554432, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00907, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04757, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04858, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05497, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05546, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05747, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06668, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06868, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-5698585) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00905, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04795, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05511, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05712, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05588, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06675, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06875, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07336, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07723, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07955, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08078, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08168, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-2140605) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00094, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00393, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00556, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00650, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00700, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-1228027) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00102, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00311, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00547, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00556, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00700, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-3522607) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00097, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00370, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00547, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00650, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00700, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2179515) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00393, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00936, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01514, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01593, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02339, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02472, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-1648269) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00389, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01130, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01514, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02101, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02339, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02596, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (858635) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00386, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01211, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01593, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02101, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02339, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-5221357) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00384, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02001, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02472, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02596, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02897, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03015, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03212, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03458, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00304
end
