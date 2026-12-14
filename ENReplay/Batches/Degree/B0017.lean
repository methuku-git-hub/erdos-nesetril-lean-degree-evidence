module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P012
public import ENReplay.Keys.P017
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (32417) 8388608, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02623, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06207, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09612, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07822, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10621, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12545, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12874, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12960, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13722, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10276, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14678, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02620 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3422569) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09904, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13105, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10399, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11170, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13933, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10276, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13458, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11196, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13965, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14678, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14826, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14858, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15069, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (7366495) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02656, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05546, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07654, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-956821) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02651, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05651, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07654, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07835, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1281471) 16777216, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02647, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06368, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07755, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09713, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10537, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-282455) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02644, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06249, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09624, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07835, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10635, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12549, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12887, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12966, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13729, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02641 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1087189) 16777216, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02642, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08253, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09813, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09995, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13068, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10366, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11089, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13526, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13901, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10293, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11216, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13992, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0033), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15076, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-941153) 8388608, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02669, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05560, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07661, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13111, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-941153) 8388608, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02669, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05560, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07661, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13111, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5194211) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02665, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06242, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12556, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14681, EN.Certificate.DegreeTransfer.P000.m0038), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5194211) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02665, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06242, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07794, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09652, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10544, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12556, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12894, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13736, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14681, EN.Certificate.DegreeTransfer.P000.m0038), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02662 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1859507) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02663, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08320, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09932, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13111, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10300, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13491, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11176, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13939, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14681, EN.Certificate.DegreeTransfer.P000.m0038), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14837, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15083, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2290909) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02690, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05567, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07665, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10586, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09918, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P000.m0039), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13484, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3637865) 33554432, #[(⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02685, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05595, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07665, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09692, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07762, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10586, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12935, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P000.m0039), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7555093) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02681, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06389, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09692, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10558, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12935, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10392, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14670, EN.Certificate.DegreeTransfer.P000.m0041), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (612305) 33554432, #[(⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02678, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06235, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09659, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07762, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10586, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12559, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12901, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12935, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13741, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10288, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13484, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14670, EN.Certificate.DegreeTransfer.P000.m0041), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02675 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (8381613) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02676, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08260, EN.Certificate.DegreeTransfer.P000.m0042), (EN.Certificate.SharedKeys.v09918, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09841, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13075, EN.Certificate.DegreeTransfer.P000.m0039), (EN.Certificate.SharedKeys.v10392, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11189, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13585, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13958, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10288, EN.Certificate.DegreeTransfer.P000.m0009), (EN.Certificate.SharedKeys.v13484, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11095, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13907, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14670, EN.Certificate.DegreeTransfer.P000.m0041), (EN.Certificate.SharedKeys.v14851, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14805, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15088, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2385727) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02711, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05574, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07672, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (265719) 4194304, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02706, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05658, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07672, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1247505) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02702, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06284, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07801, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09720, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10572, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P000.m0043), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (983953) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02699, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06214, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09638, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07828, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10649, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12521, EN.Certificate.DegreeTransfer.P000.m0043), (EN.Certificate.SharedKeys.v12908, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12972, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13762, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02696 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4865907) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02697, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08325, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09939, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v10037, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13115, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10347, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11183, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13573, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13946, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10281, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13472, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11209, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13978, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14659, EN.Certificate.DegreeTransfer.P000.m0013), (EN.Certificate.SharedKeys.v14844, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14862, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15095, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-354545) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02732, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05581, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (434113) 16777216, #[(⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07678, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-278359) 8388608, #[(⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02723, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06361, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07749, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09732, EN.Certificate.DegreeTransfer.P000.m0030), (EN.Certificate.SharedKeys.v10579, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-141387) 4194304, #[(⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02720, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06396, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09666, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10684, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12566, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12929, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12985, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13769, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02717 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1462855) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09799, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13055, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10354, EN.Certificate.DegreeTransfer.P000.m0021), (EN.Certificate.SharedKeys.v11076, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13519, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13895, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10373, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11243, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14038, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0031), (EN.Certificate.SharedKeys.v15102, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (109457) 2097152, #[(⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07691, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13089, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (109457) 2097152, #[(⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02745, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07691, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13089, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-80925) 16777216, #[(⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02741, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06375, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12573, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-80925) 16777216, #[(⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02741, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06375, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09699, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10600, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12573, EN.Certificate.DegreeTransfer.P000.m0005), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12941, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13776, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02738 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (680935) 67108864, #[(⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02739, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08234, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v09827, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13089, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10359, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13552, EN.Certificate.DegreeTransfer.P000.m0045), (EN.Certificate.SharedKeys.v11108, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v13926, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14654, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14819, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15109, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (16403425) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02766, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05609, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07768, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v09848, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11102, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13914, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3350833) 33554432, #[(⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02761, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v05672, EN.Certificate.DegreeTransfer.P000.m0029), (EN.Certificate.SharedKeys.v07700, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13914, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14876, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6261475) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02757, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06277, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07768, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09725, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10614, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12538, EN.Certificate.DegreeTransfer.P000.m0046), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11102, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13914, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14666, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14876, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (334943) 8388608, #[(⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02754, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v06291, EN.Certificate.DegreeTransfer.P000.m0001), (EN.Certificate.SharedKeys.v09678, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v07854, EN.Certificate.DegreeTransfer.P000.m0003), (EN.Certificate.SharedKeys.v10698, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v12538, EN.Certificate.DegreeTransfer.P000.m0046), (EN.Certificate.SharedKeys.v12947, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v12991, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13795, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10326, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14666, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14876, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02751 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2003157) 16777216, #[(⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02752, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08267, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v09848, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v10002, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13082, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10319, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11102, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13538, EN.Certificate.DegreeTransfer.P000.m0023), (EN.Certificate.SharedKeys.v13914, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10326, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13578, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11236, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14018, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14666, EN.Certificate.DegreeTransfer.P000.m0044), (EN.Certificate.SharedKeys.v14812, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14876, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15114, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7170113) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7170113) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02779, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v05679, EN.Certificate.DegreeTransfer.P000.m0025), (EN.Certificate.SharedKeys.v07707, EN.Certificate.DegreeTransfer.P000.m0026), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0002), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0004), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7412937) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P000.m0046), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7412937) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P000.m0035), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P000.m0032), (EN.Certificate.SharedKeys.v07841, EN.Certificate.DegreeTransfer.P000.m0027), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P000.m0036), (EN.Certificate.SharedKeys.v10719, EN.Certificate.DegreeTransfer.P000.m0028), (EN.Certificate.SharedKeys.v12516, EN.Certificate.DegreeTransfer.P000.m0046), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0006), (EN.Certificate.SharedKeys.v13004, EN.Certificate.DegreeTransfer.P000.m0007), (EN.Certificate.SharedKeys.v13821, EN.Certificate.DegreeTransfer.P000.m0008), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02772 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8624431) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02773, EN.Certificate.DegreeTransfer.P000.m0000), (EN.Certificate.SharedKeys.v08332, EN.Certificate.DegreeTransfer.P000.m0017), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P000.m0018), (EN.Certificate.SharedKeys.v10044, EN.Certificate.DegreeTransfer.P000.m0019), (EN.Certificate.SharedKeys.v13127, EN.Certificate.DegreeTransfer.P000.m0020), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P000.m0040), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0022), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0037), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0024), (EN.Certificate.SharedKeys.v10307, EN.Certificate.DegreeTransfer.P000.m0034), (EN.Certificate.SharedKeys.v13566, EN.Certificate.DegreeTransfer.P000.m0010), (EN.Certificate.SharedKeys.v11230, EN.Certificate.DegreeTransfer.P000.m0011), (EN.Certificate.SharedKeys.v14006, EN.Certificate.DegreeTransfer.P000.m0012), (EN.Certificate.SharedKeys.v14649, EN.Certificate.DegreeTransfer.P000.m0047), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0014), (EN.Certificate.SharedKeys.v14869, EN.Certificate.DegreeTransfer.P000.m0015), (EN.Certificate.SharedKeys.v15121, EN.Certificate.DegreeTransfer.P000.m0016)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6188397) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02800, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05686, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10112, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1953025) 33554432, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02795, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06403, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07867, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12646, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-26487) 524288, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02791, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06585, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07911, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10216, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10726, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-855855) 16777216, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02788, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08803, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10051, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10411, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11256, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12586, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13139, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13623, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14051, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02785 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3958627) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02786, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08838, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10112, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v12646, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13189, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10656, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11340, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13661, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14102, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13599, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14600, EN.Certificate.DegreeTransfer.P000.m0061), (EN.Certificate.SharedKeys.v14684, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14880, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14780, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14955, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15126, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15288, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1218457) 33554432, #[(⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02815, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v05693, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10733, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1106539) 67108864, #[(⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10221, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10733, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1106539) 67108864, #[(⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02810, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v06431, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07873, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10221, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10733, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-385683) 8388608, #[(⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02807, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08810, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13606, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02806 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-385683) 8388608, #[(⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02807, EN.Certificate.DegreeTransfer.P000.m0080), (EN.Certificate.SharedKeys.v08810, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10446, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11268, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12593, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13145, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14057, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13606, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14695, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14899, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15133, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15295, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2614087) 33554432, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02834, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05698, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07879, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10058, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2804143) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02829, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06438, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07879, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1152675) 16777216, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02825, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06599, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07923, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10226, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10745, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1941477) 33554432, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02822, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08677, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10058, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10439, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11262, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12600, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13151, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13635, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14064, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02819 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1720943) 33554432, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02820, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08845, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10117, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12657, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13202, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10663, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11353, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13675, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14122, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13498, EN.Certificate.DegreeTransfer.P000.m0078), (EN.Certificate.SharedKeys.v14605, EN.Certificate.DegreeTransfer.P000.m0084), (EN.Certificate.SharedKeys.v14688, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14892, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14787, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14967, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15138, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15300, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2733819) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02855, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05705, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (126037) 8388608, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02850, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06445, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07885, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3130931) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02846, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06592, EN.Certificate.DegreeTransfer.P000.m0073), (EN.Certificate.SharedKeys.v07917, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10233, EN.Certificate.DegreeTransfer.P000.m0066), (EN.Certificate.SharedKeys.v10752, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3059683) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02843, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08817, EN.Certificate.DegreeTransfer.P000.m0077), (EN.Certificate.SharedKeys.v10077, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v10453, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11275, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v12607, EN.Certificate.DegreeTransfer.P000.m0074), (EN.Certificate.SharedKeys.v13158, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v13642, EN.Certificate.DegreeTransfer.P000.m0068), (EN.Certificate.SharedKeys.v14070, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02840 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1481571) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02841, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v08684, EN.Certificate.DegreeTransfer.P000.m0079), (EN.Certificate.SharedKeys.v10063, EN.Certificate.DegreeTransfer.P000.m0083), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P000.m0069), (EN.Certificate.SharedKeys.v13195, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v10628, EN.Certificate.DegreeTransfer.P000.m0075), (EN.Certificate.SharedKeys.v11307, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v13668, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14115, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v13505, EN.Certificate.DegreeTransfer.P000.m0086), (EN.Certificate.SharedKeys.v14610, EN.Certificate.DegreeTransfer.P000.m0085), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0071), (EN.Certificate.SharedKeys.v14906, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14727, EN.Certificate.DegreeTransfer.P000.m0076), (EN.Certificate.SharedKeys.v14962, EN.Certificate.DegreeTransfer.P000.m0082), (EN.Certificate.SharedKeys.v15145, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15307, EN.Certificate.DegreeTransfer.P000.m0064)]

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-861731) 16777216, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02876, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v05719, EN.Certificate.DegreeTransfer.P000.m0049), (EN.Certificate.SharedKeys.v07892, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v07930, EN.Certificate.DegreeTransfer.P000.m0051), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10084, EN.Certificate.DegreeTransfer.P000.m0053), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13164, EN.Certificate.DegreeTransfer.P000.m0055), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v10124, EN.Certificate.DegreeTransfer.P000.m0057), (EN.Certificate.SharedKeys.v13208, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v11360, EN.Certificate.DegreeTransfer.P000.m0059), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14615, EN.Certificate.DegreeTransfer.P000.m0081), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v14995, EN.Certificate.DegreeTransfer.P000.m0063), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02861 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2717631) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02871, EN.Certificate.DegreeTransfer.P000.m0048), (EN.Certificate.SharedKeys.v06410, EN.Certificate.DegreeTransfer.P000.m0065), (EN.Certificate.SharedKeys.v07892, EN.Certificate.DegreeTransfer.P000.m0050), (EN.Certificate.SharedKeys.v10221, EN.Certificate.DegreeTransfer.P000.m0087), (EN.Certificate.SharedKeys.v10759, EN.Certificate.DegreeTransfer.P000.m0052), (EN.Certificate.SharedKeys.v10418, EN.Certificate.DegreeTransfer.P000.m0067), (EN.Certificate.SharedKeys.v11281, EN.Certificate.DegreeTransfer.P000.m0054), (EN.Certificate.SharedKeys.v13628, EN.Certificate.DegreeTransfer.P000.m0088), (EN.Certificate.SharedKeys.v14076, EN.Certificate.DegreeTransfer.P000.m0056), (EN.Certificate.SharedKeys.v12650, EN.Certificate.DegreeTransfer.P000.m0089), (EN.Certificate.SharedKeys.v13208, EN.Certificate.DegreeTransfer.P000.m0058), (EN.Certificate.SharedKeys.v13682, EN.Certificate.DegreeTransfer.P000.m0070), (EN.Certificate.SharedKeys.v14129, EN.Certificate.DegreeTransfer.P000.m0060), (EN.Certificate.SharedKeys.v14702, EN.Certificate.DegreeTransfer.P000.m0090), (EN.Certificate.SharedKeys.v14920, EN.Certificate.DegreeTransfer.P000.m0062), (EN.Certificate.SharedKeys.v15176, EN.Certificate.DegreeTransfer.P000.m0072), (EN.Certificate.SharedKeys.v15338, EN.Certificate.DegreeTransfer.P000.m0064)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01136
end
