module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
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
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7624901) 33554432, degreeTerms% "01217 1;01227 -1;04036 -1;04301 -1;05346 -1;05934 -1;06118 -1;06529 -1;08740 -1;08995 -1;05630 -1;06571 -1;08424 -1;09014 -1;09685 -1;10264 -1;10691 -1;10910 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01227 P002.0680;04036 P002.0681;04301 P002.0653;05346 P002.0669;05934 P002.0655;06118 P002.0677;06529 P002.0657;08740 P002.0671;08995 P002.0659;05630 P002.0682;06571 P002.0661;08424 P002.0673;09014 P002.0663;09685 P002.0679;10264 P002.0693;10691 P002.0675;10910 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2620583) 67108864, degreeTerms% "01217 1;01223 -1;04921 -1;05290 -1;05346 -1;05934 -1;08260 -1;08411 -1;08740 -1;08995 -1;08279 -1;08775 -1;08424 -1;09014 -1;10392 -1;10677 -1;10691 -1;10910 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01223 P002.0680;04921 P002.0688;05290 P002.0654;05346 P002.0669;05934 P002.0655;08260 P002.0689;08411 P002.0658;08740 P002.0671;08995 P002.0659;08279 P002.0672;08775 P002.0662;08424 P002.0673;09014 P002.0663;10392 P002.0674;10677 P002.0666;10691 P002.0675;10910 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4513751) 67108864, degreeTerms% "01217 1;01220 -1;05122 -1;05595 -1;06118 -1;06529 -1;08260 -1;08411 -1;08740 -1;08995 -1;09553 -1;09692 -1;09685 -1;10264 -1;10392 -1;10677 -1;10691 -1;10910 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01220 P002.0680;05122 P002.0676;05595 P002.0656;06118 P002.0677;06529 P002.0657;08260 P002.0689;08411 P002.0658;08740 P002.0671;08995 P002.0659;09553 P002.0694;09692 P002.0686;09685 P002.0679;10264 P002.0693;10392 P002.0674;10677 P002.0666;10691 P002.0675;10910 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (545293) 16777216, degreeTerms% "01217 1;01218 -1;05164 -1;06150 -1;05630 -1;06571 -1;08279 -1;08775 -1;08424 -1;09014 -1;09553 -1;09692 -1;09685 -1;10264 -1;10392 -1;10677 -1;10691 -1;10910 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01218 P002.0680;05164 P002.0683;06150 P002.0660;05630 P002.0682;06571 P002.0661;08279 P002.0672;08775 P002.0662;08424 P002.0673;09014 P002.0663;09553 P002.0694;09692 P002.0686;09685 P002.0679;10264 P002.0693;10392 P002.0674;10677 P002.0666;10691 P002.0675;10910 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-953471) 33554432, degreeTerms% "00402 1;00414 -1;00947 -1;01627 -1;01623 -1;02364 -1;02423 -1;02934 -1;02925 -1;03467 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00414 P001.0481;00947 P001.0523;01623 P002.0684;01627 P001.0525;02364 P002.0685;02423 P001.0577;02925 P001.0528;02934 P001.0570;03467 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3632357) 67108864, degreeTerms% "00402 1;00405 -1;01248 -1;01627 -1;02155 -1;02364 -1;02630 -1;02934 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00405 P001.0481;01248 P001.0535;01627 P001.0525;02155 P001.0532;02364 P002.0685;02630 P001.0536;02934 P001.0570;03221 P001.0534;03467 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (603045) 33554432, degreeTerms% "00402 1;00408 -1;01244 -1;01623 -1;02155 -1;02364 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00408 P001.0481;01244 P001.0572;01623 P002.0684;02155 P001.0532;02364 P002.0685;02621 P001.0573;02925 P001.0528;03221 P001.0534;03467 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-298299) 33554432, degreeTerms% "00402 1;00403 -1;01835 -1;02423 -1;02630 -1;02934 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00403 P001.0481;01835 P001.0537;02423 P001.0577;02621 P001.0573;02925 P001.0528;02630 P001.0536;02934 P001.0570;03221 P001.0534;03467 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4927023) 67108864, degreeTerms% "01238 1;01253 -1;04023 -1;04308 -1;05339 -1;05948 -1;05616 -1;06550 -1;08418 -1;09002 -1;06162 -1;06613 -1;08866 -1;09075 -1;09666 -1;10247 -1;10684 -1;10917 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01253 P002.0680;04023 P002.0652;04308 P002.0653;05339 P002.0654;05948 P002.0655;05616 P002.0656;06550 P002.0657;08418 P002.0658;09002 P002.0659;06162 P002.0660;06613 P002.0661;08866 P002.0662;09075 P002.0663;09666 P002.0664;10247 P002.0665;10684 P002.0666;10917 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1540237) 33554432, degreeTerms% "01238 1;01248 -1;04062 -1;04308 -1;05388 -1;05948 -1;06137 -1;06550 -1;08761 -1;09002 -1;05644 -1;06613 -1;08465 -1;09075 -1;09706 -1;10247 -1;10719 -1;10917 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01248 P002.0680;04062 P002.0681;04308 P002.0653;05388 P002.0669;05948 P002.0655;06137 P002.0677;06550 P002.0657;08761 P002.0671;09002 P002.0659;05644 P002.0682;06613 P002.0661;08465 P002.0673;09075 P002.0663;09706 P002.0679;10247 P002.0665;10719 P002.0675;10917 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2220161) 67108864, degreeTerms% "01238 1;01244 -1;04926 -1;05339 -1;05388 -1;05948 -1;08274 -1;08418 -1;08761 -1;09002 -1;08313 -1;08866 -1;08465 -1;09075 -1;10399 -1;10684 -1;10719 -1;10917 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01244 P002.0680;04926 P002.0668;05339 P002.0654;05388 P002.0669;05948 P002.0655;08274 P002.0670;08418 P002.0658;08761 P002.0671;09002 P002.0659;08313 P002.0672;08866 P002.0662;08465 P002.0673;09075 P002.0663;10399 P002.0674;10684 P002.0666;10719 P002.0675;10917 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (113589) 67108864, degreeTerms% "01238 1;01241 -1;05143 -1;05616 -1;06137 -1;06550 -1;08274 -1;08418 -1;08761 -1;09002 -1;09534 -1;09666 -1;09706 -1;10247 -1;10399 -1;10684 -1;10719 -1;10917 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01241 P002.0680;05143 P002.0676;05616 P002.0656;06137 P002.0677;06550 P002.0657;08274 P002.0670;08418 P002.0658;08761 P002.0671;09002 P002.0659;09534 P002.0678;09666 P002.0664;09706 P002.0679;10247 P002.0665;10399 P002.0674;10684 P002.0666;10719 P002.0675;10917 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01238 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1243769) 67108864, degreeTerms% "01238 1;01239 -1;05171 -1;06162 -1;05644 -1;06613 -1;08313 -1;08866 -1;08465 -1;09075 -1;09534 -1;09666 -1;09706 -1;10247 -1;10399 -1;10684 -1;10719 -1;10917 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01239 P002.0680;05171 P002.0683;06162 P002.0660;05644 P002.0682;06613 P002.0661;08313 P002.0672;08866 P002.0662;08465 P002.0673;09075 P002.0663;09534 P002.0678;09666 P002.0664;09706 P002.0679;10247 P002.0665;10399 P002.0674;10684 P002.0666;10719 P002.0675;10917 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8399949) 67108864, degreeTerms% "01259 1;01266 -1;04043 -1;04314 -1;05353 -1;05954 -1;05623 -1;06564 -2;08431 -1;09021 -2;06143 -1;08782 -1;09678 -1;10259 -1;10698 -1;10924 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01266 P002.0651;04043 P002.0652;04314 P002.0653;05353 P002.0654;05954 P002.0655;05623 P002.0656;06564 P002.0657;08431 P002.0658;09021 P002.0659;06143 P002.0660;06564 P002.0661;08782 P002.0662;09021 P002.0663;09678 P002.0664;10259 P002.0665;10698 P002.0666;10924 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-8399949) 67108864, degreeTerms% "01259 1;01266 -1;04043 -1;04314 -1;05353 -1;05954 -1;06143 -1;06564 -2;08782 -1;09021 -2;05623 -1;08431 -1;09678 -1;10259 -1;10698 -1;10924 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01266 P002.0651;04043 P002.0652;04314 P002.0653;05353 P002.0654;05954 P002.0655;05623 P002.0656;06564 P002.0657;08431 P002.0658;09021 P002.0659;06143 P002.0660;06564 P002.0661;08782 P002.0662;09021 P002.0663;09678 P002.0664;10259 P002.0665;10698 P002.0666;10924 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-20189267) 67108864, degreeTerms% "01259 1;01263 -1;04931 -1;05353 -2;05954 -1;08284 -2;08431 -2;08782 -2;09021 -2;10406 -1;10698 -2;10924 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01263 P002.0651;04931 P002.0668;05353 P002.0654;05353 P002.0669;05954 P002.0655;08284 P002.0670;08431 P002.0658;08782 P002.0671;09021 P002.0659;08284 P002.0672;08782 P002.0662;08431 P002.0673;09021 P002.0663;10406 P002.0674;10698 P002.0666;10698 P002.0675;10924 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1000941) 16777216, degreeTerms% "01259 1;01260 -1;05150 -1;05623 -1;06143 -1;06564 -1;08284 -1;08431 -1;08782 -1;09021 -1;09548 -1;09678 -2;10259 -1;10406 -1;10698 -2;10924 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01260 P002.0651;05150 P002.0676;05623 P002.0656;06143 P002.0677;06564 P002.0657;08284 P002.0670;08431 P002.0658;08782 P002.0671;09021 P002.0659;09548 P002.0678;09678 P002.0664;09678 P002.0679;10259 P002.0665;10406 P002.0674;10698 P002.0666;10698 P002.0675;10924 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01259 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1000941) 16777216, degreeTerms% "01259 1;01260 -1;05150 -1;06143 -1;05623 -1;06564 -1;08284 -1;08782 -1;08431 -1;09021 -1;09548 -1;09678 -2;10259 -1;10406 -1;10698 -2;10924 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01260 P002.0651;05150 P002.0676;05623 P002.0656;06143 P002.0677;06564 P002.0657;08284 P002.0670;08431 P002.0658;08782 P002.0671;09021 P002.0659;09548 P002.0678;09678 P002.0664;09678 P002.0679;10259 P002.0665;10406 P002.0674;10698 P002.0666;10698 P002.0675;10924 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6527921) 67108864, degreeTerms% "00474 1;00477 -1;01287 -1;01705 -1;02559 -1;03104 -1;02635 -1;03229 -1;03095 -1;03606 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00477 P002.0695;01287 P002.0696;02559 P002.0697;02635 P002.0698;03095 P002.0699;01705 P002.0700;03104 P002.0701;03229 P002.0702;03606 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1688985) 33554432, degreeTerms% "00474 1;00475 -1;01419 -1;01705 -1;02623 -1;03104 -1;02775 -1;03229 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00475 P002.0695;01419 P002.0704;02623 P002.0705;02775 P002.0706;03219 P002.0707;01705 P002.0700;03104 P002.0701;03229 P002.0702;03606 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1049661) 67108864, degreeTerms% "00474 1;00486 -1;01278 -1;02559 -1;02623 -1;03104 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00486 P002.0695;01278 P002.0708;01698 P002.0709;02559 P002.0697;03095 P002.0699;02623 P002.0705;03219 P002.0707;03104 P002.0701;03606 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-10588305) 67108864, degreeTerms% "00474 1;00482 -1;01415 -1;02635 -1;02775 -1;03229 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00482 P002.0695;01415 P002.0710;01698 P002.0709;02635 P002.0698;03095 P002.0699;02775 P002.0706;03219 P002.0707;03229 P002.0702;03606 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5613537) 33554432, degreeTerms% "01272 1;01287 -1;04068 -1;04318 -1;05490 -1;06655 -1;05539 -1;06710 -1;08337 -1;09217 -1;07246 -1;07781 -1;09855 -1;10474 -1;09904 -1;10530 -1;10995 -1;11421 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01287 P002.0708;04068 P002.0711;04318 P002.0712;05490 P002.0713;06655 P002.0714;05539 P002.0715;06710 P002.0716;08337 P002.0717;09217 P002.0718;07246 P002.0719;07781 P002.0720;09855 P002.0721;10474 P002.0722;09904 P002.0723;10530 P002.0724;10995 P002.0725;11421 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (155009) 16777216, degreeTerms% "01272 1;01282 -1;04209 -1;04318 -1;06207 -1;06655 -1;06256 -1;06710 -1;09088 -1;09217 -1;07594 -1;07781 -1;10276 -1;10474 -1;10307 -1;10530 -1;11196 -1;11421 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01282 P002.0708;04209 P002.0727;04318 P002.0712;06207 P002.0728;06655 P002.0714;06256 P002.0729;06710 P002.0716;09088 P002.0730;09217 P002.0718;07594 P002.0731;07781 P002.0720;10276 P002.0732;10474 P002.0722;10307 P002.0733;10530 P002.0724;11196 P002.0734;11421 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1912269) 67108864, degreeTerms% "01272 1;01278 -1;04990 -1;05490 -1;06207 -1;06655 -1;07407 -1;08337 -1;09088 -1;09217 -1;09744 -1;09855 -1;10276 -1;10474 -1;10929 -1;10995 -1;11196 -1;11421 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01278 P002.0708;04990 P002.0735;05490 P002.0713;06207 P002.0728;06655 P002.0714;07407 P002.0736;08337 P002.0717;09088 P002.0730;09217 P002.0718;09744 P002.0737;09855 P002.0721;10276 P002.0732;10474 P002.0722;10929 P002.0738;10995 P002.0725;11196 P002.0734;11421 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4265147) 67108864, degreeTerms% "01272 1;01275 -1;05012 -1;05539 -1;06256 -1;06710 -1;07407 -1;08337 -1;09088 -1;09217 -1;09758 -1;09904 -1;10307 -1;10530 -1;10929 -1;10995 -1;11196 -1;11421 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01275 P002.0708;05012 P002.0739;05539 P002.0715;06256 P002.0729;06710 P002.0716;07407 P002.0736;08337 P002.0717;09088 P002.0730;09217 P002.0718;09758 P002.0740;09904 P002.0723;10307 P002.0733;10530 P002.0724;10929 P002.0738;10995 P002.0725;11196 P002.0734;11421 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01272 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3767097) 33554432, degreeTerms% "01272 1;01273 -1;07037 -1;07246 -1;07594 -1;07781 -1;09744 -1;09855 -1;10276 -1;10474 -1;09758 -1;09904 -1;10307 -1;10530 -1;10929 -1;10995 -1;11196 -1;11421 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01273 P002.0708;07037 P002.0741;07246 P002.0719;07594 P002.0731;07781 P002.0720;09744 P002.0737;09855 P002.0721;10276 P002.0732;10474 P002.0722;09758 P002.0740;09904 P002.0723;10307 P002.0733;10530 P002.0724;10929 P002.0738;10995 P002.0725;11196 P002.0734;11421 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6449983) 67108864, degreeTerms% "00502 1;00509 -1;01304 -1;01721 -1;02580 -2;03141 -2;03153 -1;03623 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00509 P002.0695;01304 P002.0708;01721 P002.0709;02580 P002.0697;03141 P002.0699;02580 P002.0705;03141 P002.0707;03153 P002.0701;03623 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4908375) 67108864, degreeTerms% "00502 1;00506 -1;01437 -1;01721 -1;02699 -2;03141 -2;03235 -1;03623 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00506 P002.0695;01437 P002.0710;01721 P002.0709;02699 P002.0698;03141 P002.0699;02699 P002.0742;03141 P002.0707;03235 P002.0702;03623 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00503 P002.0743;01336 P002.0696;02580 P002.0697;02699 P002.0698;03141 P002.0699;01730 P002.0700;03153 P002.0701;03235 P002.0702;03623 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00503 P002.0743;01336 P002.0696;02580 P002.0697;02699 P002.0698;03141 P002.0699;01730 P002.0700;03153 P002.0701;03235 P002.0702;03623 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-26245406285614234431907495576711697) 192449643524248874817623493827362816, degreeTerms% "01293 1;01304 -1;04074 -1;04324 -1;05497 -2;06668 -2;08344 -1;09224 -1;07252 -1;07788 -1;09862 -2;10481 -2;11002 -1;11428 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01304 P002.0708;04074 P002.0711;04324 P002.0712;05497 P002.0713;06668 P002.0714;05497 P002.0715;06668 P002.0716;08344 P002.0717;09224 P002.0718;07252 P002.0719;07788 P002.0720;09862 P002.0721;10481 P002.0722;09862 P002.0723;10481 P002.0724;11002 P002.0725;11428 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-66561786383058122592785012661778811) 1732046791718239873358611444446265344, degreeTerms% "01293 1;01300 -1;04216 -1;04324 -1;06214 -2;06668 -2;09094 -1;09224 -1;07601 -1;07788 -1;10281 -2;10481 -2;11203 -1;11428 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01300 P002.0708;04216 P002.0727;04324 P002.0712;06214 P002.0728;06668 P002.0714;06214 P002.0729;06668 P002.0716;09094 P002.0730;09224 P002.0718;07601 P002.0731;07788 P002.0720;10281 P002.0744;10481 P002.0722;10281 P002.0733;10481 P002.0724;11203 P002.0734;11428 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-752461) 16777216, degreeTerms% "01293 1;01296 -1;04994 -1;05497 -1;06214 -1;06668 -1;07420 -1;08344 -1;09094 -1;09224 -1;09747 -1;09862 -1;10281 -1;10481 -1;10933 -1;11002 -1;11203 -1;11428 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01296 P002.0745;04994 P002.0735;05497 P002.0713;06214 P002.0728;06668 P002.0714;07420 P002.0736;08344 P002.0717;09094 P002.0730;09224 P002.0718;09747 P002.0746;09862 P002.0721;10281 P002.0744;10481 P002.0722;10933 P002.0747;11002 P002.0725;11203 P002.0734;11428 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-752461) 16777216, degreeTerms% "01293 1;01296 -1;04994 -1;05497 -1;06214 -1;06668 -1;07420 -1;08344 -1;09094 -1;09224 -1;09747 -1;09862 -1;10281 -1;10481 -1;10933 -1;11002 -1;11203 -1;11428 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01296 P002.0745;04994 P002.0735;05497 P002.0713;06214 P002.0728;06668 P002.0714;07420 P002.0736;08344 P002.0717;09094 P002.0730;09224 P002.0718;09747 P002.0746;09862 P002.0721;10281 P002.0744;10481 P002.0722;10933 P002.0747;11002 P002.0725;11203 P002.0734;11428 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01293 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-151321556629834929300664118651105183) 1539597148193990998540987950618902528, degreeTerms% "01293 1;01294 -1;07044 -1;07252 -1;07601 -1;07788 -1;09747 -2;09862 -2;10281 -2;10481 -2;10933 -1;11002 -1;11203 -1;11428 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01294 P002.0708;07044 P002.0741;07252 P002.0719;07601 P002.0731;07788 P002.0720;09747 P002.0746;09862 P002.0721;10281 P002.0744;10481 P002.0722;09747 P002.0740;09862 P002.0723;10281 P002.0733;10481 P002.0724;10933 P002.0747;11002 P002.0725;11203 P002.0734;11428 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1339837) 67108864, degreeTerms% "01309 1;01324 -1;04079 -1;04330 -1;05511 -1;06675 -1;05553 -1;06716 -1;08357 -1;09230 -1;07226 -1;07755 -1;09869 -1;10488 -1;09911 -1;10537 -1;11008 -1;11434 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01324 P002.0708;04079 P002.0711;04330 P002.0712;05511 P002.0713;06675 P002.0714;05553 P002.0715;06716 P002.0716;08357 P002.0717;09230 P002.0718;07226 P002.0719;07755 P002.0720;09869 P002.0721;10488 P002.0722;09911 P002.0723;10537 P002.0724;11008 P002.0725;11434 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1141971) 16777216, degreeTerms% "01309 1;01319 -1;04222 -1;04330 -1;06221 -1;06675 -1;06263 -1;06716 -1;09099 -1;09230 -1;07570 -1;07755 -1;10281 -1;10488 -1;10314 -1;10537 -1;11209 -1;11434 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01319 P002.0708;04222 P002.0727;04330 P002.0712;06221 P002.0728;06675 P002.0714;06263 P002.0729;06716 P002.0716;09099 P002.0730;09230 P002.0718;07570 P002.0731;07755 P002.0720;10281 P002.0732;10488 P002.0722;10314 P002.0748;10537 P002.0724;11209 P002.0734;11434 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7424491) 67108864, degreeTerms% "01309 1;01315 -1;05001 -1;05511 -1;06221 -1;06675 -1;07432 -1;08357 -1;09099 -1;09230 -1;09747 -1;09869 -1;10281 -1;10488 -1;10939 -1;11008 -1;11209 -1;11434 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01315 P002.0708;05001 P002.0735;05511 P002.0713;06221 P002.0728;06675 P002.0714;07432 P002.0736;08357 P002.0717;09099 P002.0730;09230 P002.0718;09747 P002.0749;09869 P002.0721;10281 P002.0732;10488 P002.0722;10939 P002.0747;11008 P002.0725;11209 P002.0734;11434 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (516741) 8388608, degreeTerms% "01309 1;01312 -1;05019 -1;05553 -1;06263 -1;06716 -1;07432 -1;08357 -1;09099 -1;09230 -1;09765 -1;09911 -1;10314 -1;10537 -1;10939 -1;11008 -1;11209 -1;11434 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01312 P002.0708;05019 P002.0739;05553 P002.0715;06263 P002.0729;06716 P002.0716;07432 P002.0736;08357 P002.0717;09099 P002.0730;09230 P002.0718;09765 P002.0750;09911 P002.0723;10314 P002.0748;10537 P002.0724;10939 P002.0747;11008 P002.0725;11209 P002.0734;11434 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01309 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4461297) 33554432, degreeTerms% "01309 1;01310 -1;07017 -1;07226 -1;07570 -1;07755 -1;09747 -1;09869 -1;10281 -1;10488 -1;09765 -1;09911 -1;10314 -1;10537 -1;10939 -1;11008 -1;11209 -1;11434 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01310 P002.0708;07017 P002.0741;07226 P002.0719;07570 P002.0731;07755 P002.0720;09747 P002.0749;09869 P002.0721;10281 P002.0732;10488 P002.0722;09765 P002.0750;09911 P002.0723;10314 P002.0748;10537 P002.0724;10939 P002.0747;11008 P002.0725;11209 P002.0734;11434 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7896423) 67108864, degreeTerms% "00490 1;00491 -1;01345 -1;01733 -1;02575 -1;03157 -1;02711 -1;03241 -1;03132 -1;03617 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00491 P002.0695;01345 P002.0704;02575 P002.0705;02711 P002.0742;03132 P002.0707;01733 P002.0700;03157 P002.0701;03241 P002.0702;03617 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-605651) 16777216, degreeTerms% "00490 1;00493 -1;01340 -1;01733 -1;02568 -1;03157 -1;02702 -1;03241 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00493 P002.0695;01340 P002.0696;02568 P002.0697;02702 P002.0698;03127 P002.0699;01733 P002.0700;03157 P002.0701;03241 P002.0702;03617 P002.0703"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-815347) 16777216, degreeTerms% "00490 1;00503 -1;01296 -1;02575 -1;02568 -1;03157 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00503 P002.0695;01296 P002.0708;01713 P002.0709;02568 P002.0697;03127 P002.0699;02575 P002.0705;03132 P002.0707;03157 P002.0701;03617 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4042115) 33554432, degreeTerms% "00490 1;00496 -1;01433 -1;02711 -1;02702 -1;03241 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00496 P002.0695;01433 P002.0710;01713 P002.0709;02702 P002.0698;03127 P002.0699;02711 P002.0742;03132 P002.0707;03241 P002.0702;03617 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2770387) 67108864, degreeTerms% "01330 1;01345 -1;04086 -1;04336 -1;05518 -1;06682 -1;05574 -1;06729 -1;08371 -1;09258 -1;07257 -1;07801 -1;09890 -1;10516 -1;09939 -1;10572 -1;11033 -1;11441 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01345 P002.0708;04086 P002.0711;04336 P002.0712;05518 P002.0713;06682 P002.0714;05574 P002.0715;06729 P002.0716;08371 P002.0717;09258 P002.0718;07257 P002.0719;07801 P002.0720;09890 P002.0721;10516 P002.0722;09939 P002.0723;10572 P002.0724;11033 P002.0725;11441 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-21330053973935240455528782616161701) 866023395859119936679305722223132672, degreeTerms% "01330 1;01340 -1;04229 -1;04336 -1;06228 -1;06682 -1;06284 -1;06729 -1;09111 -1;09258 -1;07607 -1;07801 -1;10293 -1;10516 -1;10347 -1;10572 -1;11216 -1;11441 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01340 P002.0708;04229 P002.0727;04336 P002.0712;06228 P002.0728;06682 P002.0714;06284 P002.0729;06729 P002.0716;09111 P002.0730;09258 P002.0718;07607 P002.0731;07801 P002.0720;10293 P002.0732;10516 P002.0722;10347 P002.0733;10572 P002.0724;11216 P002.0734;11441 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1522369) 33554432, degreeTerms% "01330 1;01336 -1;04994 -1;05518 -1;06228 -1;06682 -1;07413 -1;08371 -1;09111 -1;09258 -1;09747 -1;09890 -1;10293 -1;10516 -1;10939 -1;11033 -1;11216 -1;11441 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01336 P002.0708;04994 P002.0751;05518 P002.0713;06228 P002.0728;06682 P002.0714;07413 P002.0736;08371 P002.0717;09111 P002.0730;09258 P002.0718;09747 P002.0737;09890 P002.0721;10293 P002.0732;10516 P002.0722;10939 P002.0738;11033 P002.0725;11216 P002.0734;11441 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (5168221) 33554432, degreeTerms% "01330 1;01333 -1;05037 -1;05574 -1;06284 -1;06729 -1;07413 -1;08371 -1;09111 -1;09258 -1;09785 -1;09939 -1;10347 -1;10572 -1;10939 -1;11033 -1;11216 -1;11441 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01333 P002.0708;05037 P002.0739;05574 P002.0715;06284 P002.0729;06729 P002.0716;07413 P002.0736;08371 P002.0717;09111 P002.0730;09258 P002.0718;09785 P002.0740;09939 P002.0723;10347 P002.0733;10572 P002.0724;10939 P002.0738;11033 P002.0725;11216 P002.0734;11441 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2414249) 8388608, degreeTerms% "01330 1;01331 -1;07050 -1;07257 -1;07607 -1;07801 -1;09747 -1;09890 -1;10293 -1;10516 -1;09785 -1;09939 -1;10347 -1;10572 -1;10939 -1;11033 -1;11216 -1;11441 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01331 P002.0708;07050 P002.0741;07257 P002.0719;07607 P002.0731;07801 P002.0720;09747 P002.0737;09890 P002.0721;10293 P002.0732;10516 P002.0722;09785 P002.0740;09939 P002.0723;10347 P002.0733;10572 P002.0724;10939 P002.0738;11033 P002.0725;11216 P002.0734;11441 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-27478303) 67108864, degreeTerms% "00514 1;00515 -1;01366 -1;01745 -1;02614 -1;03191 -1;02669 -1;03186 -1;03182 -1;03633 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00515 P002.0695;01366 P002.0752;02669 P002.0705;02614 P002.0706;03182 P002.0753;01745 P002.0700;03186 P002.0701;03191 P002.0754;03633 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2279469) 33554432, degreeTerms% "00514 1;00517 -1;01361 -1;01745 -1;02665 -1;03191 -1;02610 -1;03186 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00517 P002.0695;01361 P002.0696;02610 P002.0697;02665 P002.0755;03177 P002.0699;01745 P002.0700;03186 P002.0701;03191 P002.0754;03633 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-19209719) 67108864, degreeTerms% "00514 1;00519 -1;01357 -1;02614 -1;02665 -1;03191 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00519 P002.0695;01357 P002.0756;01741 P002.0709;02665 P002.0755;03177 P002.0699;02614 P002.0706;03182 P002.0753;03191 P002.0754;03633 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5934067) 67108864, degreeTerms% "00514 1;00521 -1;01354 -1;02669 -1;02610 -1;03186 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00521 P002.0757;01354 P002.0708;01741 P002.0709;02610 P002.0697;03177 P002.0699;02669 P002.0705;03182 P002.0753;03186 P002.0701;03633 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-31388244663127079877973551522031) 141976867225561692967630759002112, degreeTerms% "01351 1;01366 -1;04092 -1;04342 -1;05532 -1;06696 -1;05560 -1;06722 -1;08385 -1;09265 -1;07263 -1;07808 -1;09897 -1;10523 -1;09932 -1;10565 -1;11040 -1;11448 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01366 P002.0708;04092 P002.0711;04342 P002.0712;05532 P002.0713;06696 P002.0714;05560 P002.0715;06722 P002.0716;08385 P002.0717;09265 P002.0718;07263 P002.0719;07808 P002.0720;09897 P002.0721;10523 P002.0722;09932 P002.0723;10565 P002.0724;11040 P002.0725;11448 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-18174651) 67108864, degreeTerms% "01351 1;01361 -1;04234 -1;04342 -1;06242 -1;06696 -1;06270 -1;06722 -1;09118 -1;09265 -1;07612 -1;07808 -1;10300 -1;10523 -1;10340 -1;10565 -1;11223 -1;11448 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01361 P002.0708;04234 P002.0727;04342 P002.0712;06242 P002.0728;06696 P002.0714;06270 P002.0729;06722 P002.0716;09118 P002.0730;09265 P002.0718;07612 P002.0731;07808 P002.0720;10300 P002.0732;10523 P002.0722;10340 P002.0733;10565 P002.0724;11223 P002.0734;11448 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (23609287) 67108864, degreeTerms% "01351 1;01357 -1;05008 -1;05532 -1;06242 -1;06696 -1;07425 -1;08385 -1;09118 -1;09265 -1;09754 -1;09897 -1;10300 -1;10523 -1;10949 -1;11040 -1;11223 -1;11448 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01357 P002.0708;05008 P002.0735;05532 P002.0713;06242 P002.0728;06696 P002.0714;07425 P002.0736;08385 P002.0717;09118 P002.0730;09265 P002.0718;09754 P002.0758;09897 P002.0721;10300 P002.0732;10523 P002.0722;10949 P002.0738;11040 P002.0725;11223 P002.0734;11448 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1455289) 8388608, degreeTerms% "01351 1;01354 -1;05026 -1;05560 -1;06270 -1;06722 -1;07425 -1;08385 -1;09118 -1;09265 -1;09781 -1;09932 -1;10340 -1;10565 -1;10949 -1;11040 -1;11223 -1;11448 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01354 P002.0708;05026 P002.0739;05560 P002.0715;06270 P002.0729;06722 P002.0716;07425 P002.0736;08385 P002.0717;09118 P002.0730;09265 P002.0718;09781 P002.0759;09932 P002.0723;10340 P002.0733;10565 P002.0724;10949 P002.0738;11040 P002.0725;11223 P002.0734;11448 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01351 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (43128243800319898283331415186033) 141976867225561692967630759002112, degreeTerms% "01351 1;01352 -1;07057 -1;07263 -1;07612 -1;07808 -1;09754 -1;09897 -1;10300 -1;10523 -1;09781 -1;09932 -1;10340 -1;10565 -1;10949 -1;11040 -1;11223 -1;11448 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01352 P002.0708;07057 P002.0741;07263 P002.0719;07612 P002.0731;07808 P002.0720;09754 P002.0758;09897 P002.0721;10300 P002.0732;10523 P002.0722;09781 P002.0759;09932 P002.0723;10340 P002.0733;10565 P002.0724;10949 P002.0738;11040 P002.0725;11223 P002.0734;11448 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-167871) 16777216, degreeTerms% "01372 1;01383 -1;04098 -1;04349 -1;05616 -2;06741 -2;08418 -1;09272 -1;07215 -1;07749 -1;09946 -2;10579 -2;11047 -1;11455 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01383 P002.0708;04098 P002.0711;04349 P002.0712;05616 P002.0713;06741 P002.0714;05616 P002.0715;06741 P002.0716;08418 P002.0717;09272 P002.0718;07215 P002.0719;07749 P002.0720;09946 P002.0721;10579 P002.0722;09946 P002.0723;10579 P002.0724;11047 P002.0725;11455 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4767475) 16777216, degreeTerms% "01372 1;01379 -1;04245 -1;04349 -1;06298 -2;06741 -2;09125 -1;09272 -1;07564 -1;07749 -1;10307 -2;10579 -2;11230 -1;11455 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01379 P002.0708;04245 P002.0727;04349 P002.0712;06298 P002.0728;06741 P002.0714;06298 P002.0729;06741 P002.0716;09125 P002.0730;09272 P002.0718;07564 P002.0731;07749 P002.0720;10307 P002.0732;10579 P002.0722;10307 P002.0748;10579 P002.0724;11230 P002.0734;11455 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1459520044524587225600724263348537081) 12144133315005644969679264602004652032, degreeTerms% "01372 1;01375 -1;05044 -1;05616 -1;06298 -1;06741 -1;07469 -1;08418 -1;09125 -1;09272 -1;09758 -1;09946 -1;10307 -1;10579 -1;10956 -1;11047 -1;11230 -1;11455 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01375 P002.0745;05044 P002.0735;05616 P002.0713;06298 P002.0728;06741 P002.0714;07469 P002.0736;08418 P002.0717;09125 P002.0730;09272 P002.0718;09758 P002.0749;09946 P002.0721;10307 P002.0732;10579 P002.0722;10956 P002.0747;11047 P002.0725;11230 P002.0734;11455 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-8065355) 67108864, degreeTerms% "01372 1;01375 -1;05044 -1;05616 -1;06298 -1;06741 -1;07469 -1;08418 -1;09125 -1;09272 -1;09758 -1;09946 -1;10307 -1;10579 -1;10956 -1;11047 -1;11230 -1;11455 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01375 P002.0745;05044 P002.0735;05616 P002.0713;06298 P002.0728;06741 P002.0714;07469 P002.0736;08418 P002.0717;09125 P002.0730;09272 P002.0718;09758 P002.0749;09946 P002.0721;10307 P002.0732;10579 P002.0722;10956 P002.0747;11047 P002.0725;11230 P002.0734;11455 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01372 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2285477) 8388608, degreeTerms% "01372 1;01373 -1;07011 -1;07215 -1;07564 -1;07749 -1;09758 -2;09946 -2;10307 -2;10579 -2;10956 -1;11047 -1;11230 -1;11455 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01373 P002.0708;07011 P002.0741;07215 P002.0719;07564 P002.0731;07749 P002.0720;09758 P002.0749;09946 P002.0721;10307 P002.0732;10579 P002.0722;09758 P002.0750;09946 P002.0723;10307 P002.0748;10579 P002.0724;10956 P002.0747;11047 P002.0725;11230 P002.0734;11455 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00560
end
