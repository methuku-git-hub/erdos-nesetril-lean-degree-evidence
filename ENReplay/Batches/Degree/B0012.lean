module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01864 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1773573) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01879, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04503, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06228, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06249, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12292, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01864 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1527493) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01874, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04757, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06087, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07103, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07135, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11953, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01864 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (742985) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01870, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05087, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06228, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07103, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11953, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01864 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1045557) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01867, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05185, EN.Certificate.DegreeTransfer.P002.m0956), (EN.Certificate.SharedKeys.v06249, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v07135, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08691, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v08556, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09111, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11953, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12042, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01864 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-500509) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01865, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06037, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12292, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07226, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12341, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09513, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09541, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09911, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12678, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12759, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13331, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2911557) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00424, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01896, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02484, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02678, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02678, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03247, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03493, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-2799209) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00436, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00972, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01637, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01637, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02373, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02484, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03493, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (4332101) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00427, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01220, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01637, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02166, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02373, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02678, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03247, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03493, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (4332101) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00427, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01220, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01637, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02166, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02373, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02678, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02982, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03247, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03493, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01885 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (1726297) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01896, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04509, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06100, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06235, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06235, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09105, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12056, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12322, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12383, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01885 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-286675) 8388608, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01892, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04776, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06100, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07142, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07142, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11959, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12056, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07269, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12383, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01885 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-2166775) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01888, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05122, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06235, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07142, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08550, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09105, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11959, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12056, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12812, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01885 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-2166775) 67108864, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01888, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05122, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06235, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07142, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08705, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08550, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09105, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11959, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12056, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12812, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01885 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (1825391) 33554432, #[(⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01886, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06057, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12322, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07269, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12383, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09553, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09925, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12689, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12812, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12979, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13121, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13338, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01901 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-4647) 262144, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01912, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04514, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06137, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12286, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v12434, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0954), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01901 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-2674491) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01908, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04834, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06137, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11965, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07275, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12434, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01901 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-4943049) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01904, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05192, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08570, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11965, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01901 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-4943049) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01904, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05192, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06298, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07209, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08761, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08570, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09125, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11965, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12062, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01901 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-6760589) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01902, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05968, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12286, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v07275, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12434, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0953), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P003.m0962), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0954), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12735, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v12818, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13344, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01917 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2012121) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01932, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04525, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06305, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08768, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06326, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12309, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v12365, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12538, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12582, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01917 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-4764083) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01927, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04802, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06143, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07123, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08768, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07182, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11970, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07233, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12365, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09848, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01917 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (2447865) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01923, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05094, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06305, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07123, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08768, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08582, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11970, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12538, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09848, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P002.m0937)]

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01917 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-758045) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01920, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05199, EN.Certificate.DegreeTransfer.P002.m0956), (EN.Certificate.SharedKeys.v06326, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v07182, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08782, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v08582, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09135, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11970, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12072, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09593, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12582, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01917 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-57523) 262144, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01918, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05980, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12309, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v07233, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12365, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09527, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12538, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09848, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12639, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09593, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12582, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09974, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12728, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12773, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13350, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01938 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (1854191) 8388608, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01949, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04532, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06156, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09130, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12079, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12313, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v12417, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01938 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-5503511) 33554432, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01945, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04840, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06156, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07202, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07202, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11976, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12079, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07286, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12417, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v13131, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01938 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (10497011) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01941, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05129, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07202, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08576, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09130, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11976, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12079, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12822, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13131, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P002.m0937)]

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01938 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (10497011) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01941, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05129, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06312, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07202, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08796, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08576, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09130, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11976, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12079, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v12822, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13131, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01938 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (14563625) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01939, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05993, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12313, EN.Certificate.DegreeTransfer.P002.m0930), (EN.Certificate.SharedKeys.v07286, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12417, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0957), (EN.Certificate.SharedKeys.v09586, EN.Certificate.DegreeTransfer.P003.m0962), (EN.Certificate.SharedKeys.v12578, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v10023, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12742, EN.Certificate.DegreeTransfer.P002.m0958), (EN.Certificate.SharedKeys.v12822, EN.Certificate.DegreeTransfer.P003.m0961), (EN.Certificate.SharedKeys.v12998, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13131, EN.Certificate.DegreeTransfer.P002.m0959), (EN.Certificate.SharedKeys.v13357, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-8362567) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00530, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-4861317) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00530, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-3084933) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00450, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00683, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-1266981) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00271, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01969, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-259685) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00290, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00877, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v01447, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02277, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02423, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-296853) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00280, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01108, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01447, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02277, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02555, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00270 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (979249) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00274, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01163, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01521, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02277, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02925, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03090, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03336, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01954 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-13390877) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01969, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04538, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12286, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01954 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2679891) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01964, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04782, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06162, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07097, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07155, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11982, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01954 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (61185) 4194304, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01960, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05066, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06333, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07097, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11982, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01954 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-1039479) 33554432, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01957, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05206, EN.Certificate.DegreeTransfer.P002.m0956), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v07155, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08866, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09154, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11982, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12101, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01954 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-1326637) 8388608, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01955, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06024, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12286, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07215, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12335, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09508, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09574, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09946, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12710, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12746, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13363, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-11029667) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00106, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00317, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00560, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00560, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00706, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00373, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00560, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00638, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00706, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00373, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00560, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00638, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00706, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4197693) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00306, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01986, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02452, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02589, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02589, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03111, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03357, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (21955) 4194304, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00318, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00893, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v01463, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01463, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02293, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02452, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03357, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (392119) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00309, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01121, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01463, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02050, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02293, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02589, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03111, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03357, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00305 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (392119) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00309, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01121, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01463, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02050, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02293, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02589, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03111, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03357, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01975 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-2575449) 8388608, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01986, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04544, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06169, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06354, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06354, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09167, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12108, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12298, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12348, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01975 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-873073) 16777216, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01982, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04789, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06169, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07109, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07109, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11988, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12108, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07221, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12348, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01975 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-202993) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01978, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05101, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06354, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07109, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08630, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09167, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11988, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12108, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01975 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-202993) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01978, EN.Certificate.DegreeTransfer.P002.m0946), (EN.Certificate.SharedKeys.v05101, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06354, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07109, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08630, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09167, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11988, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12108, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01975 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-28661699) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01976, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v06031, EN.Certificate.DegreeTransfer.P002.m0951), (EN.Certificate.SharedKeys.v12298, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v07221, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12348, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0949), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0932), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P002.m0934), (EN.Certificate.SharedKeys.v09820, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12753, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13011, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13062, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13370, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-2726735) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00093, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00383, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00550, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00644, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00697, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-11259031) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00308, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00544, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00550, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00697, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-4269325) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00096, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00367, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00544, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00644, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00697, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-669075) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00365, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02006, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02464, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02592, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02885, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02741, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03001, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03198, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03444, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-1142585) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00384, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00926, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v01500, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01579, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02325, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02464, EN.Certificate.DegreeTransfer.P003.m0965), (EN.Certificate.SharedKeys.v02885, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03001, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03444, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-154301) 4194304, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00374, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01123, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01500, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02087, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02325, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02592, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02885, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03198, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03444, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00364 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-32445) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00368, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01205, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01579, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02087, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02325, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02741, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03001, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03198, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03444, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01991 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1935685) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02006, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04549, EN.Certificate.DegreeTransfer.P002.m0922), (EN.Certificate.SharedKeys.v06182, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v06340, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v08831, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v06375, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v08880, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v09147, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v12125, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v12303, EN.Certificate.DegreeTransfer.P002.m0955), (EN.Certificate.SharedKeys.v12353, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12573, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01991 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-814035) 33554432, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02001, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v04809, EN.Certificate.DegreeTransfer.P002.m0938), (EN.Certificate.SharedKeys.v06182, EN.Certificate.DegreeTransfer.P002.m0923), (EN.Certificate.SharedKeys.v07116, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08831, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v07168, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08880, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v11994, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12125, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v07240, EN.Certificate.DegreeTransfer.P002.m0942), (EN.Certificate.SharedKeys.v12353, EN.Certificate.DegreeTransfer.P002.m0931), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01991 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (704693) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01997, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05073, EN.Certificate.DegreeTransfer.P002.m0947), (EN.Certificate.SharedKeys.v06340, EN.Certificate.DegreeTransfer.P002.m0924), (EN.Certificate.SharedKeys.v07116, EN.Certificate.DegreeTransfer.P002.m0939), (EN.Certificate.SharedKeys.v08831, EN.Certificate.DegreeTransfer.P002.m0925), (EN.Certificate.SharedKeys.v08602, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09147, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11994, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12125, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09520, EN.Certificate.DegreeTransfer.P003.m0960), (EN.Certificate.SharedKeys.v12528, EN.Certificate.DegreeTransfer.P003.m0963), (EN.Certificate.SharedKeys.v09834, EN.Certificate.DegreeTransfer.P002.m0943), (EN.Certificate.SharedKeys.v12621, EN.Certificate.DegreeTransfer.P002.m0933), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01991 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-4082373) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01994, EN.Certificate.DegreeTransfer.P002.m0921), (EN.Certificate.SharedKeys.v05136, EN.Certificate.DegreeTransfer.P002.m0956), (EN.Certificate.SharedKeys.v06375, EN.Certificate.DegreeTransfer.P002.m0926), (EN.Certificate.SharedKeys.v07168, EN.Certificate.DegreeTransfer.P002.m0940), (EN.Certificate.SharedKeys.v08880, EN.Certificate.DegreeTransfer.P002.m0927), (EN.Certificate.SharedKeys.v08602, EN.Certificate.DegreeTransfer.P002.m0948), (EN.Certificate.SharedKeys.v09147, EN.Certificate.DegreeTransfer.P002.m0928), (EN.Certificate.SharedKeys.v11994, EN.Certificate.DegreeTransfer.P002.m0941), (EN.Certificate.SharedKeys.v12125, EN.Certificate.DegreeTransfer.P002.m0929), (EN.Certificate.SharedKeys.v09581, EN.Certificate.DegreeTransfer.P002.m0952), (EN.Certificate.SharedKeys.v12573, EN.Certificate.DegreeTransfer.P003.m0964), (EN.Certificate.SharedKeys.v09960, EN.Certificate.DegreeTransfer.P002.m0944), (EN.Certificate.SharedKeys.v12717, EN.Certificate.DegreeTransfer.P002.m0935), (EN.Certificate.SharedKeys.v12789, EN.Certificate.DegreeTransfer.P002.m0950), (EN.Certificate.SharedKeys.v13017, EN.Certificate.DegreeTransfer.P002.m0936), (EN.Certificate.SharedKeys.v13098, EN.Certificate.DegreeTransfer.P002.m0945), (EN.Certificate.SharedKeys.v13376, EN.Certificate.DegreeTransfer.P002.m0937)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00816
end
