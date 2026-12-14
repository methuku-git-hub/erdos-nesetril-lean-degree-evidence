module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayMin.Minimum7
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
namespace EN.Certificate.ReplayDegreeRows.Rows02176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-441627) 33554432, degreeTerms% "00107 1;00108 -1;00392 -1;00573 -1;00649 -1;00715 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00108 P001.0443;00392 P001.0483;00573 P001.0482;00649 P001.0479;00715 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (72875) 67108864, degreeTerms% "00107 1;00109 -1;00381 -1;00572 -1;00649 -1;00715 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00109 P001.0443;00381 P001.0477;00572 P001.0478;00649 P001.0479;00715 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-195) 2097152, degreeTerms% "00379 1;00382 -1;01140 -1;01513 -1;02100 -1;02338 -1;02606 -1;02896 -1;03206 -1;03452 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00382 P001.0481;01140 P001.0531;01513 P001.0524;02100 P001.0532;02338 P001.0526;02606 P001.0533;02896 P001.0528;03206 P001.0534;03452 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (157147) 67108864, degreeTerms% "00379 1;00392 -1;00935 -1;01513 -1;01587 -1;02338 -1;02471 -1;02896 -1;03005 -1;03452 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00392 P001.0481;00935 P001.0523;01513 P001.0524;01587 P001.0525;02338 P001.0526;02471 P001.0527;02896 P001.0528;03005 P001.0529;03452 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-110803) 67108864, degreeTerms% "00379 1;00381 -1;01210 -1;02100 -1;01587 -1;02338 -1;02740 -1;03206 -1;03005 -1;03452 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00381 P001.0481;01210 P001.0535;01587 P001.0525;02100 P001.0532;02338 P001.0526;02740 P001.0536;03005 P001.0529;03206 P001.0534;03452 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00379 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559561) 33554432, degreeTerms% "00379 1;00380 -1;02000 -1;02606 -1;02471 -1;02896 -1;02740 -1;03206 -1;03005 -1;03452 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00380 P001.0481;02000 P001.0537;02471 P001.0527;02606 P001.0533;02896 P001.0528;02740 P001.0536;03005 P001.0529;03206 P001.0534;03452 P001.0530"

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (70467) 4194304, degreeTerms% "00320 1;00326 -1;00902 -1;01481 -1;01480 -1;02306 -1;02458 -1;02859 -1;02856 -1;03369 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00326 P001.0481;00902 P001.0523;01480 P001.0524;01481 P001.0525;02306 P001.0526;02458 P001.0527;02856 P001.0528;02859 P001.0570;03369 P001.0530"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (856399) 67108864, degreeTerms% "00320 1;00322 -1;01139 -1;01481 -1;02063 -1;02306 -1;02605 -1;02859 -1;03123 -1;03369 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00322 P001.0481;01139 P001.0535;01481 P001.0525;02063 P001.0532;02306 P001.0526;02605 P001.0536;02859 P001.0570;03123 P001.0534;03369 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7953257) 67108864, degreeTerms% "00320 1;00323 -1;01138 -1;01480 -1;02063 -1;02306 -1;02602 -1;02856 -1;03123 -1;03369 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00323 P001.0481;01138 P001.0572;01480 P001.0524;02063 P001.0532;02306 P001.0526;02602 P001.0573;02856 P001.0528;03123 P001.0534;03369 P001.0530"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1025839) 67108864, degreeTerms% "00320 1;00321 -1;01984 -1;02458 -1;02605 -1;02859 -1;02602 -1;02856 -1;03123 -1;03369 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00321 P001.0481;01984 P001.0537;02458 P001.0527;02602 P001.0573;02856 P001.0528;02605 P001.0536;02859 P001.0570;03123 P001.0534;03369 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-157493) 67108864, degreeTerms% "01135 1;01140 -1;03978 -1;04265 -1;05226 -1;05894 -1;05510 -1;06423 -1;08356 -1;08927 -1;06098 -1;06450 -1;08689 -1;08947 -1;09637 -1;10239 -1;10633 -1;10882 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01140 P002.0680;03978 P002.0652;04265 P002.0653;05226 P002.0654;05894 P002.0655;05510 P002.0656;06423 P002.0657;08356 P002.0658;08927 P002.0659;06098 P002.0660;06450 P002.0661;08689 P002.0662;08947 P002.0663;09637 P002.0664;10239 P002.0665;10633 P002.0666;10882 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-232573) 33554432, degreeTerms% "01135 1;01139 -1;03990 -1;04265 -1;05246 -1;05894 -1;06080 -1;06423 -1;08669 -1;08927 -1;05530 -1;06450 -1;08369 -1;08947 -1;09650 -1;10239 -1;10646 -1;10882 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01139 P002.0680;03990 P002.0681;04265 P002.0653;05246 P002.0669;05894 P002.0655;06080 P002.0677;06423 P002.0657;08669 P002.0671;08927 P002.0659;05530 P002.0682;06450 P002.0661;08369 P002.0673;08947 P002.0663;09650 P002.0679;10239 P002.0665;10646 P002.0675;10882 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-915065) 16777216, degreeTerms% "01135 1;01138 -1;04913 -1;05226 -1;05246 -1;05894 -1;08238 -1;08356 -1;08669 -1;08927 -1;08251 -1;08689 -1;08369 -1;08947 -1;10364 -1;10633 -1;10646 -1;10882 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01138 P002.0680;04913 P002.0668;05226 P002.0654;05246 P002.0669;05894 P002.0655;08238 P002.0670;08356 P002.0658;08669 P002.0671;08927 P002.0659;08251 P002.0672;08689 P002.0662;08369 P002.0673;08947 P002.0663;10364 P002.0674;10633 P002.0666;10646 P002.0675;10882 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-397065) 33554432, degreeTerms% "01135 1;01137 -1;05079 -1;05510 -1;06080 -1;06423 -1;08238 -1;08356 -1;08669 -1;08927 -1;09526 -1;09637 -1;09650 -1;10239 -1;10364 -1;10633 -1;10646 -1;10882 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01137 P002.0680;05079 P002.0676;05510 P002.0656;06080 P002.0677;06423 P002.0657;08238 P002.0670;08356 P002.0658;08669 P002.0671;08927 P002.0659;09526 P002.0678;09637 P002.0664;09650 P002.0679;10239 P002.0665;10364 P002.0674;10633 P002.0666;10646 P002.0675;10882 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01135 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6569) 4194304, degreeTerms% "01135 1;01136 -1;05105 -1;06098 -1;05530 -1;06450 -1;08251 -1;08689 -1;08369 -1;08947 -1;09526 -1;09637 -1;09650 -1;10239 -1;10364 -1;10633 -1;10646 -1;10882 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01136 P002.0680;05105 P002.0683;06098 P002.0660;05530 P002.0682;06450 P002.0661;08251 P002.0672;08689 P002.0662;08369 P002.0673;08947 P002.0663;09526 P002.0678;09637 P002.0664;09650 P002.0679;10239 P002.0665;10364 P002.0674;10633 P002.0666;10646 P002.0675;10882 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-825745) 67108864, degreeTerms% "00896 1;00902 -1;03841 -1;04136 -1;04135 -1;04650 -1;04865 -2;05710 -2;05707 -2;06865 -2;07333 -1;07920 -1;07919 -1;08165 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00902 P001.0523;03841 P001.0538;04135 P001.0539;04136 P001.0540;04650 P001.0541;04865 P001.0542;05707 P001.0543;05710 P001.0574;06865 P001.0545;04865 P001.0546;05707 P001.0547;05710 P001.0575;06865 P001.0549;07333 P001.0550;07919 P001.0551;07920 P001.0552;08165 P001.0553"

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

end EN.Certificate.ReplayDegreeRows.Rows02176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2262031) 67108864, degreeTerms% "00896 1;00898 -1;03977 -1;04136 -1;04569 -1;04650 -1;05509 -2;05710 -2;06665 -2;06865 -2;07720 -1;07920 -1;08075 -1;08165 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00898 P001.0523;03977 P001.0562;04136 P001.0540;04569 P001.0555;04650 P001.0541;05509 P001.0563;05710 P001.0574;06665 P001.0557;06865 P001.0545;05509 P001.0564;05710 P001.0575;06665 P001.0559;06865 P001.0549;07720 P001.0565;07920 P001.0552;08075 P001.0561;08165 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-11117) 524288, degreeTerms% "00896 1;00899 -1;03976 -1;04135 -1;04569 -1;04650 -1;05506 -2;05707 -2;06665 -2;06865 -2;07719 -1;07919 -1;08075 -1;08165 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00899 P001.0523;03976 P001.0554;04135 P001.0539;04569 P001.0555;04650 P001.0541;05506 P001.0556;05707 P001.0543;06665 P001.0557;06865 P001.0545;05506 P001.0558;05707 P001.0547;06665 P001.0559;06865 P001.0549;07719 P001.0560;07919 P001.0551;08075 P001.0561;08165 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00896 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-617895) 33554432, degreeTerms% "00896 1;00897 -1;04792 -1;04865 -1;05509 -1;05710 -1;05506 -1;05707 -1;06665 -1;06865 -1;07223 -1;07333 -1;07720 -1;07920 -1;07719 -1;07919 -1;08075 -1;08165 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00897 P001.0566;04792 P001.0567;04865 P001.0542;05506 P001.0556;05707 P001.0543;05509 P001.0563;05710 P001.0574;06665 P001.0557;06865 P001.0545;07223 P001.0568;07333 P001.0550;07719 P001.0560;07919 P001.0551;07720 P001.0565;07920 P001.0552;08075 P001.0561;08165 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-617895) 33554432, degreeTerms% "00896 1;00897 -1;04792 -1;04865 -1;05509 -1;05710 -1;05506 -1;05707 -1;06665 -1;06865 -1;07223 -1;07333 -1;07720 -1;07920 -1;07719 -1;07919 -1;08075 -1;08165 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-866973) 67108864, degreeTerms% "03973 1;03978 -1;15976 -1;16047 -1;16305 -1;16486 -1;16349 -1;16581 -1;17700 -1;17825 -1;16746 -2;16972 -2;18157 -2;18559 -2;18255 -2;18681 -2;19154 -2;19672 -2;19409 -1;19472 -1;20073 -1;20392 -1;20175 -1;20442 -1;20535 -1;20641 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03978 P002.0652;15976 P005.1612;16047 P005.1613;16305 P005.1614;16486 P005.1615;16349 P005.1616;16581 P005.1617;17700 P005.1618;17825 P005.1619;16746 P005.1620;16972 P005.1621;18157 P005.1622;18559 P005.1623;18255 P005.1624;18681 P005.1625;19154 P005.1626;19672 P005.1627;16746 P005.1628;16972 P005.1629;18157 P005.1630;18559 P005.1631;18255 P005.1632;18681 P005.1633;19154 P005.1634;19672 P005.1635;19409 P005.1636;19472 P005.1637;20073 P005.1638;20392 P005.1639;20175 P005.1640;20442 P005.1641;20535 P005.1642;20641 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-126729) 67108864, degreeTerms% "03973 1;03977 -1;16023 -1;16047 -1;16438 -1;16486 -1;16528 -1;16581 -1;17787 -1;17825 -1;16914 -2;16972 -2;18468 -2;18559 -2;18635 -2;18681 -2;19606 -2;19672 -2;18991 -1;19472 -1;20363 -1;20392 -1;20415 -1;20442 -1;20583 -1;20641 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03977 P002.0652;16023 P005.1644;16047 P005.1613;16438 P005.1645;16486 P005.1615;16528 P005.1646;16581 P005.1617;17787 P005.1647;17825 P005.1619;16914 P005.1648;16972 P005.1621;18468 P005.1649;18559 P005.1623;18635 P005.1650;18681 P005.1625;19606 P005.1651;19672 P005.1627;16914 P005.1652;16972 P005.1629;18468 P005.1653;18559 P005.1631;18635 P005.1654;18681 P005.1633;19606 P005.1655;19672 P005.1635;18991 P005.1656;19472 P005.1637;20363 P005.1657;20392 P005.1639;20415 P005.1658;20442 P005.1641;20583 P005.1659;20641 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-71453) 16777216, degreeTerms% "03973 1;03976 -1;16231 -1;16305 -1;16438 -1;16486 -1;17680 -1;17700 -1;17787 -1;17825 -1;18084 -2;18157 -2;18468 -2;18559 -2;19099 -2;19154 -2;19606 -2;19672 -2;20034 -1;20073 -1;20363 -1;20392 -1;20487 -1;20535 -1;20583 -1;20641 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03976 P002.0652;16231 P005.1660;16305 P005.1614;16438 P005.1645;16486 P005.1615;17680 P005.1661;17700 P005.1618;17787 P005.1647;17825 P005.1619;18084 P005.1662;18157 P005.1622;18468 P005.1649;18559 P005.1623;19099 P005.1663;19154 P005.1626;19606 P005.1651;19672 P005.1627;18084 P005.1664;18157 P005.1630;18468 P005.1653;18559 P005.1631;19099 P005.1665;19154 P005.1634;19606 P005.1655;19672 P005.1635;20034 P005.1666;20073 P005.1638;20363 P005.1657;20392 P005.1639;20487 P005.1667;20535 P005.1642;20583 P005.1659;20641 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (278823) 16777216, degreeTerms% "03973 1;03975 -1;16283 -1;16349 -1;16528 -1;16581 -1;17680 -1;17700 -1;17787 -1;17825 -1;18218 -2;18255 -2;18635 -2;18681 -2;19099 -2;19154 -2;19606 -2;19672 -2;20136 -1;20175 -1;20415 -1;20442 -1;20487 -1;20535 -1;20583 -1;20641 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03975 P002.0652;16283 P005.1668;16349 P005.1616;16528 P005.1646;16581 P005.1617;17680 P005.1661;17700 P005.1618;17787 P005.1647;17825 P005.1619;18218 P005.1669;18255 P005.1624;18635 P005.1650;18681 P005.1625;19099 P005.1663;19154 P005.1626;19606 P005.1651;19672 P005.1627;18218 P005.1670;18255 P005.1632;18635 P005.1654;18681 P005.1633;19099 P005.1665;19154 P005.1634;19606 P005.1655;19672 P005.1635;20136 P005.1671;20175 P005.1640;20415 P005.1658;20442 P005.1641;20487 P005.1667;20535 P005.1642;20583 P005.1659;20641 P005.1643"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03973 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (859599) 33554432, degreeTerms% "03973 1;03974 -1;16696 -1;16746 -1;16914 -1;16972 -1;18084 -1;18157 -1;18468 -1;18559 -1;18218 -1;18255 -1;18635 -1;18681 -1;19099 -1;19154 -1;19606 -1;19672 -1;18942 -1;19409 -1;18991 -1;19472 -1;20034 -1;20073 -1;20363 -1;20392 -1;20136 -1;20175 -1;20415 -1;20442 -1;20487 -1;20535 -1;20583 -1;20641 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03974 P005.1672;16696 P005.1673;16746 P005.1620;16914 P005.1648;16972 P005.1621;18084 P005.1662;18157 P005.1622;18468 P005.1649;18559 P005.1623;18218 P005.1669;18255 P005.1624;18635 P005.1650;18681 P005.1625;19099 P005.1663;19154 P005.1626;19606 P005.1651;19672 P005.1627;18942 P005.1674;19409 P005.1636;18991 P005.1656;19472 P005.1637;20034 P005.1666;20073 P005.1638;20363 P005.1657;20392 P005.1639;20136 P005.1671;20175 P005.1640;20415 P005.1658;20442 P005.1641;20487 P005.1667;20535 P005.1642;20583 P005.1659;20641 P005.1643"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (859599) 33554432, degreeTerms% "03973 1;03974 -1;16696 -1;16746 -1;16914 -1;16972 -1;18084 -1;18157 -1;18468 -1;18559 -1;18218 -1;18255 -1;18635 -1;18681 -1;19099 -1;19154 -1;19606 -1;19672 -1;18942 -1;19409 -1;18991 -1;19472 -1;20034 -1;20073 -1;20363 -1;20392 -1;20136 -1;20175 -1;20415 -1;20442 -1;20487 -1;20535 -1;20583 -1;20641 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (48473) 67108864, degreeTerms% "00354 1;00361 -1;00923 -1;01497 -1;01575 -1;02322 -1;02447 -1;02838 -1;02955 -1;03390 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00361 P001.0481;00923 P001.0523;01497 P001.0524;01575 P001.0525;02322 P001.0526;02447 P001.0577;02838 P001.0528;02955 P001.0570;03390 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1124779) 33554432, degreeTerms% "00354 1;00357 -1;01160 -1;01497 -1;02084 -1;02322 -1;02584 -1;02838 -1;03144 -1;03390 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00357 P001.0481;01160 P001.0572;01497 P001.0524;02084 P001.0532;02322 P001.0526;02584 P001.0573;02838 P001.0528;03144 P001.0534;03390 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-655967) 16777216, degreeTerms% "00354 1;00356 -1;01201 -1;01575 -1;02084 -1;02322 -1;02657 -1;02955 -1;03144 -1;03390 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00356 P001.0481;01201 P001.0535;01575 P001.0525;02084 P001.0532;02322 P001.0526;02657 P001.0536;02955 P001.0570;03144 P001.0534;03390 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00354 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-202753) 33554432, degreeTerms% "00354 1;00355 -1;01877 -1;02447 -1;02584 -1;02838 -1;02657 -1;02955 -1;03144 -1;03390 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00355 P001.0481;01877 P001.0537;02447 P001.0577;02584 P001.0573;02838 P001.0528;02657 P001.0536;02955 P001.0570;03144 P001.0534;03390 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-252579) 33554432, degreeTerms% "01156 1;01161 -1;03985 -1;04271 -1;05240 -1;05900 -1;05517 -1;06430 -1;08363 -1;08934 -1;06092 -1;06443 -1;08696 -1;08954 -1;09630 -1;10232 -1;10640 -1;10889 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01161 P002.0680;03985 P002.0652;04271 P002.0653;05240 P002.0654;05900 P002.0655;05517 P002.0656;06430 P002.0657;08363 P002.0658;08934 P002.0659;06092 P002.0660;06443 P002.0661;08696 P002.0662;08954 P002.0663;09630 P002.0664;10232 P002.0665;10640 P002.0666;10889 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (744065) 67108864, degreeTerms% "01156 1;01160 -1;03996 -1;04271 -1;05253 -1;05900 -1;06086 -1;06430 -1;08676 -1;08934 -1;05523 -1;06443 -1;08376 -1;08954 -1;09643 -1;10232 -1;10653 -1;10889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01160 P002.0680;03996 P002.0681;04271 P002.0653;05253 P002.0669;05900 P002.0655;06086 P002.0677;06430 P002.0657;08676 P002.0671;08934 P002.0659;05523 P002.0682;06443 P002.0661;08376 P002.0673;08954 P002.0663;09643 P002.0679;10232 P002.0665;10653 P002.0675;10889 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-668709) 33554432, degreeTerms% "01156 1;01159 -1;04920 -1;05240 -1;05253 -1;05900 -1;08245 -1;08363 -1;08676 -1;08934 -1;08258 -1;08696 -1;08376 -1;08954 -1;10371 -1;10640 -1;10653 -1;10889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01159 P002.0680;04920 P002.0668;05240 P002.0654;05253 P002.0669;05900 P002.0655;08245 P002.0670;08363 P002.0658;08676 P002.0671;08934 P002.0659;08258 P002.0672;08696 P002.0662;08376 P002.0673;08954 P002.0663;10371 P002.0674;10640 P002.0666;10653 P002.0675;10889 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (848527) 67108864, degreeTerms% "01156 1;01158 -1;05086 -1;05517 -1;06086 -1;06430 -1;08245 -1;08363 -1;08676 -1;08934 -1;09519 -1;09630 -1;09643 -1;10232 -1;10371 -1;10640 -1;10653 -1;10889 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01158 P002.0680;05086 P002.0676;05517 P002.0656;06086 P002.0677;06430 P002.0657;08245 P002.0670;08363 P002.0658;08676 P002.0671;08934 P002.0659;09519 P002.0678;09630 P002.0664;09643 P002.0679;10232 P002.0665;10371 P002.0674;10640 P002.0666;10653 P002.0675;10889 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01156 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (992045) 33554432, degreeTerms% "01156 1;01157 -1;05091 -1;06092 -1;05523 -1;06443 -1;08258 -1;08696 -1;08376 -1;08954 -1;09519 -1;09630 -1;09643 -1;10232 -1;10371 -1;10640 -1;10653 -1;10889 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01157 P002.0680;05091 P002.0683;06092 P002.0660;05523 P002.0682;06443 P002.0661;08258 P002.0672;08696 P002.0662;08376 P002.0673;08954 P002.0663;09519 P002.0678;09630 P002.0664;09643 P002.0679;10232 P002.0665;10371 P002.0674;10640 P002.0666;10653 P002.0675;10889 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-689879) 33554432, degreeTerms% "00914 1;00923 -1;03847 -1;04142 -1;04165 -1;04656 -1;04861 -1;05703 -1;05749 -1;06872 -1;04872 -1;05717 -1;05755 -1;06879 -1;07340 -1;07927 -1;07958 -1;08172 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00923 P001.0523;03847 P001.0538;04142 P001.0539;04165 P001.0540;04656 P001.0541;04861 P001.0578;05703 P001.0543;05749 P001.0574;06872 P001.0545;04872 P001.0546;05717 P001.0547;05755 P001.0548;06879 P001.0549;07340 P001.0550;07927 P001.0551;07958 P001.0552;08172 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-789065) 67108864, degreeTerms% "00914 1;00918 -1;03984 -1;04142 -1;04576 -1;04656 -1;05502 -1;05703 -1;06672 -1;06872 -1;05516 -1;05717 -1;06679 -1;06879 -1;07727 -1;07927 -1;08082 -1;08172 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00918 P001.0523;03984 P001.0554;04142 P001.0539;04576 P001.0555;04656 P001.0541;05502 P001.0556;05703 P001.0543;06672 P001.0557;06872 P001.0545;05516 P001.0558;05717 P001.0547;06679 P001.0559;06879 P001.0549;07727 P001.0560;07927 P001.0551;08082 P001.0561;08172 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (234777) 67108864, degreeTerms% "00914 1;00917 -1;04008 -1;04165 -1;04576 -1;04656 -1;05548 -1;05749 -1;06672 -1;06872 -1;05590 -1;05755 -1;06679 -1;06879 -1;07758 -1;07958 -1;08082 -1;08172 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00917 P001.0523;04008 P001.0562;04165 P001.0540;04576 P001.0555;04656 P001.0541;05548 P001.0563;05749 P001.0574;06672 P001.0557;06872 P001.0545;05590 P001.0564;05755 P001.0548;06679 P001.0559;06879 P001.0549;07758 P001.0565;07958 P001.0552;08082 P001.0561;08172 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-952031) 33554432, degreeTerms% "00914 1;00916 -1;04761 -1;04861 -1;05502 -1;05703 -1;05548 -1;05749 -1;06672 -1;06872 -1;07230 -1;07340 -1;07727 -1;07927 -1;07758 -1;07958 -1;08082 -1;08172 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00916 P001.0523;04761 P001.0567;04861 P001.0578;05502 P001.0556;05703 P001.0543;05548 P001.0563;05749 P001.0574;06672 P001.0557;06872 P001.0545;07230 P001.0568;07340 P001.0550;07727 P001.0560;07927 P001.0551;07758 P001.0565;07958 P001.0552;08082 P001.0561;08172 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00914 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-719251) 67108864, degreeTerms% "00914 1;00915 -1;04799 -1;04872 -1;05516 -1;05717 -1;05590 -1;05755 -1;06679 -1;06879 -1;07230 -1;07340 -1;07727 -1;07927 -1;07758 -1;07958 -1;08082 -1;08172 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00915 P001.0523;04799 P001.0579;04872 P001.0546;05516 P001.0558;05717 P001.0547;05590 P001.0564;05755 P001.0548;06679 P001.0559;06879 P001.0549;07230 P001.0568;07340 P001.0550;07727 P001.0560;07927 P001.0551;07758 P001.0565;07958 P001.0552;08082 P001.0561;08172 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-377965) 67108864, degreeTerms% "03979 1;03985 -1;15977 -1;16048 -1;16307 -1;16487 -1;16350 -1;16582 -1;17701 -1;17826 -1;16745 -1;16971 -1;18158 -1;18560 -1;18254 -1;18680 -1;19155 -1;19673 -1;16747 -1;16973 -1;18159 -1;18561 -1;18256 -1;18682 -1;19156 -1;19674 -1;19408 -1;19471 -1;20074 -1;20393 -1;20176 -1;20443 -1;20536 -1;20642 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03985 P002.0652;15977 P005.1612;16048 P005.1613;16307 P005.1614;16487 P005.1615;16350 P005.1616;16582 P005.1617;17701 P005.1618;17826 P005.1619;16745 P005.1620;16971 P005.1621;18158 P005.1622;18560 P005.1623;18254 P005.1624;18680 P005.1625;19155 P005.1626;19673 P005.1627;16747 P005.1628;16973 P005.1629;18159 P005.1630;18561 P005.1631;18256 P005.1632;18682 P005.1633;19156 P005.1634;19674 P005.1635;19408 P005.1636;19471 P005.1637;20074 P005.1638;20393 P005.1639;20176 P005.1640;20443 P005.1641;20536 P005.1642;20642 P005.1643"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (105) 4096, degreeTerms% "03979 1;03984 -1;16024 -1;16048 -1;16439 -1;16487 -1;16529 -1;16582 -1;17788 -1;17826 -1;16913 -1;16971 -1;18469 -1;18560 -1;18634 -1;18680 -1;19607 -1;19673 -1;16915 -1;16973 -1;18470 -1;18561 -1;18636 -1;18682 -1;19608 -1;19674 -1;18990 -1;19471 -1;20364 -1;20393 -1;20416 -1;20443 -1;20584 -1;20642 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03984 P002.0652;16024 P005.1644;16048 P005.1613;16439 P005.1645;16487 P005.1615;16529 P005.1646;16582 P005.1617;17788 P005.1647;17826 P005.1619;16913 P005.1648;16971 P005.1621;18469 P005.1649;18560 P005.1623;18634 P005.1650;18680 P005.1625;19607 P005.1651;19673 P005.1627;16915 P005.1652;16973 P005.1629;18470 P005.1653;18561 P005.1631;18636 P005.1654;18682 P005.1633;19608 P005.1655;19674 P005.1635;18990 P005.1656;19471 P005.1637;20364 P005.1657;20393 P005.1639;20416 P005.1658;20443 P005.1641;20584 P005.1659;20642 P005.1643"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-425581) 67108864, degreeTerms% "03979 1;03983 -1;16232 -1;16307 -1;16439 -1;16487 -1;17681 -1;17701 -1;17788 -1;17826 -1;18085 -1;18158 -1;18469 -1;18560 -1;19100 -1;19155 -1;19607 -1;19673 -1;18086 -1;18159 -1;18470 -1;18561 -1;19101 -1;19156 -1;19608 -1;19674 -1;20035 -1;20074 -1;20364 -1;20393 -1;20488 -1;20536 -1;20584 -1;20642 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03983 P002.0652;16232 P005.1660;16307 P005.1614;16439 P005.1645;16487 P005.1615;17681 P005.1661;17701 P005.1618;17788 P005.1647;17826 P005.1619;18085 P005.1662;18158 P005.1622;18469 P005.1649;18560 P005.1623;19100 P005.1663;19155 P005.1626;19607 P005.1651;19673 P005.1627;18086 P005.1664;18159 P005.1630;18470 P005.1653;18561 P005.1631;19101 P005.1665;19156 P005.1634;19608 P005.1655;19674 P005.1635;20035 P005.1666;20074 P005.1638;20364 P005.1657;20393 P005.1639;20488 P005.1667;20536 P005.1642;20584 P005.1659;20642 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1413965) 67108864, degreeTerms% "03979 1;03982 -1;16284 -1;16350 -1;16529 -1;16582 -1;17681 -1;17701 -1;17788 -1;17826 -1;18217 -1;18254 -1;18634 -1;18680 -1;19100 -1;19155 -1;19607 -1;19673 -1;18219 -1;18256 -1;18636 -1;18682 -1;19101 -1;19156 -1;19608 -1;19674 -1;20137 -1;20176 -1;20416 -1;20443 -1;20488 -1;20536 -1;20584 -1;20642 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03982 P002.0652;16284 P005.1668;16350 P005.1616;16529 P005.1646;16582 P005.1617;17681 P005.1661;17701 P005.1618;17788 P005.1647;17826 P005.1619;18217 P005.1669;18254 P005.1624;18634 P005.1650;18680 P005.1625;19100 P005.1663;19155 P005.1626;19607 P005.1651;19673 P005.1627;18219 P005.1670;18256 P005.1632;18636 P005.1654;18682 P005.1633;19101 P005.1665;19156 P005.1634;19608 P005.1655;19674 P005.1635;20137 P005.1671;20176 P005.1640;20416 P005.1658;20443 P005.1641;20488 P005.1667;20536 P005.1642;20584 P005.1659;20642 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (94269) 16777216, degreeTerms% "03979 1;03981 -1;16695 -1;16745 -1;16913 -1;16971 -1;18085 -1;18158 -1;18469 -1;18560 -1;18217 -1;18254 -1;18634 -1;18680 -1;19100 -1;19155 -1;19607 -1;19673 -1;18941 -1;19408 -1;18990 -1;19471 -1;20035 -1;20074 -1;20364 -1;20393 -1;20137 -1;20176 -1;20416 -1;20443 -1;20488 -1;20536 -1;20584 -1;20642 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03981 P002.0652;16695 P005.1673;16745 P005.1620;16913 P005.1648;16971 P005.1621;18085 P005.1662;18158 P005.1622;18469 P005.1649;18560 P005.1623;18217 P005.1669;18254 P005.1624;18634 P005.1650;18680 P005.1625;19100 P005.1663;19155 P005.1626;19607 P005.1651;19673 P005.1627;18941 P005.1674;19408 P005.1636;18990 P005.1656;19471 P005.1637;20035 P005.1666;20074 P005.1638;20364 P005.1657;20393 P005.1639;20137 P005.1671;20176 P005.1640;20416 P005.1658;20443 P005.1641;20488 P005.1667;20536 P005.1642;20584 P005.1659;20642 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03979 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-76451) 33554432, degreeTerms% "03979 1;03980 -1;16697 -1;16747 -1;16915 -1;16973 -1;18086 -1;18159 -1;18470 -1;18561 -1;18219 -1;18256 -1;18636 -1;18682 -1;19101 -1;19156 -1;19608 -1;19674 -1;18941 -1;19408 -1;18990 -1;19471 -1;20035 -1;20074 -1;20364 -1;20393 -1;20137 -1;20176 -1;20416 -1;20443 -1;20488 -1;20536 -1;20584 -1;20642 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03980 P002.0652;16697 P005.1675;16747 P005.1628;16915 P005.1652;16973 P005.1629;18086 P005.1664;18159 P005.1630;18470 P005.1653;18561 P005.1631;18219 P005.1670;18256 P005.1632;18636 P005.1654;18682 P005.1633;19101 P005.1665;19156 P005.1634;19608 P005.1655;19674 P005.1635;18941 P005.1674;19408 P005.1636;18990 P005.1656;19471 P005.1637;20035 P005.1666;20074 P005.1638;20364 P005.1657;20393 P005.1639;20137 P005.1671;20176 P005.1640;20416 P005.1658;20443 P005.1641;20488 P005.1667;20536 P005.1642;20584 P005.1659;20642 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2832905) 67108864, degreeTerms% "00102 1;00103 -1;00396 -1;00569 -1;00652 -1;00711 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00103 P001.0443;00396 P001.0483;00569 P001.0482;00652 P001.0479;00711 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (588743) 67108864, degreeTerms% "00102 1;00108 -1;00322 -1;00569 -1;00565 -1;00711 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00108 P001.0443;00322 P001.0481;00565 P001.0478;00569 P001.0482;00711 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00102 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-394831) 67108864, degreeTerms% "00102 1;00105 -1;00378 -1;00652 -1;00565 -1;00711 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00105 P001.0443;00378 P001.0477;00565 P001.0478;00652 P001.0479;00711 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (83445) 33554432, degreeTerms% "00311 1;00313 -1;01134 -1;01476 -1;02058 -1;02301 -1;02600 -1;02854 -1;03115 -1;03361 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00313 P001.0481;01134 P001.0535;01476 P001.0525;02058 P001.0532;02301 P001.0526;02600 P001.0536;02854 P001.0570;03115 P001.0534;03361 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (17367) 33554432, degreeTerms% "00311 1;00322 -1;00898 -1;01476 -1;01471 -1;02301 -1;02451 -1;02854 -1;02842 -1;03361 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00322 P001.0481;00898 P001.0523;01471 P001.0524;01476 P001.0525;02301 P001.0526;02451 P001.0527;02842 P001.0528;02854 P001.0570;03361 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (9017) 67108864, degreeTerms% "00311 1;00316 -1;01129 -1;02058 -1;01471 -1;02301 -1;02588 -1;03115 -1;02842 -1;03361 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00316 P001.0481;01129 P001.0572;01471 P001.0524;02058 P001.0532;02301 P001.0526;02588 P001.0573;02842 P001.0528;03115 P001.0534;03361 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00311 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (573029) 67108864, degreeTerms% "00311 1;00312 -1;01980 -1;02600 -1;02451 -1;02854 -1;02588 -1;03115 -1;02842 -1;03361 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00312 P001.0481;01980 P001.0537;02451 P001.0527;02588 P001.0573;02842 P001.0528;02600 P001.0536;02854 P001.0570;03115 P001.0534;03361 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141199) 33554432, degreeTerms% "00389 1;00396 -1;00939 -1;01518 -1;01596 -1;02343 -1;02475 -1;02901 -1;03017 -1;03461 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00396 P001.0481;00939 P001.0523;01518 P001.0524;01596 P001.0525;02343 P001.0526;02475 P001.0527;02901 P001.0528;03017 P001.0529;03461 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1221091) 67108864, degreeTerms% "00389 1;00392 -1;01139 -1;01518 -1;02105 -1;02343 -1;02605 -1;02901 -1;03215 -1;03461 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00392 P001.0481;01139 P001.0531;01518 P001.0524;02105 P001.0532;02343 P001.0526;02605 P001.0533;02901 P001.0528;03215 P001.0534;03461 P001.0530"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-643145) 67108864, degreeTerms% "00389 1;00391 -1;01214 -1;01596 -1;02105 -1;02343 -1;02746 -1;03017 -1;03215 -1;03461 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00391 P001.0481;01214 P001.0580;01596 P001.0525;02105 P001.0532;02343 P001.0526;02746 P001.0581;03017 P001.0529;03215 P001.0534;03461 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00389 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-305925) 8388608, degreeTerms% "00389 1;00390 -1;02004 -1;02475 -1;02605 -1;02901 -1;02746 -1;03017 -1;03215 -1;03461 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00390 P001.0481;02004 P001.0537;02475 P001.0527;02605 P001.0533;02901 P001.0528;02746 P001.0581;03017 P001.0529;03215 P001.0534;03461 P001.0530"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (14019) 33554432, degreeTerms% "01130 1;01134 -1;03991 -1;04264 -1;05247 -1;05893 -1;05531 -1;06451 -1;08370 -1;08948 -1;06079 -1;06422 -1;08668 -1;08926 -1;09651 -1;10238 -1;10647 -1;10881 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01134 P002.0680;03991 P002.0681;04264 P002.0653;05247 P002.0669;05893 P002.0655;06079 P002.0677;06422 P002.0657;08668 P002.0671;08926 P002.0659;05531 P002.0682;06451 P002.0661;08370 P002.0673;08948 P002.0663;09651 P002.0679;10238 P002.0665;10647 P002.0675;10881 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (225887) 33554432, degreeTerms% "01130 1;01139 -1;03977 -1;04264 -1;05225 -1;05893 -1;06099 -1;06451 -1;08690 -1;08948 -1;05509 -1;06422 -1;08355 -1;08926 -1;09636 -1;10238 -1;10632 -1;10881 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01139 P002.0680;03977 P002.0652;04264 P002.0653;05225 P002.0654;05893 P002.0655;05509 P002.0656;06422 P002.0657;08355 P002.0658;08926 P002.0659;06099 P002.0660;06451 P002.0661;08690 P002.0662;08948 P002.0663;09636 P002.0664;10238 P002.0665;10632 P002.0666;10881 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1372773) 67108864, degreeTerms% "01130 1;01133 -1;04912 -1;05247 -1;05225 -1;05893 -1;08252 -1;08370 -1;08690 -1;08948 -1;08237 -1;08668 -1;08355 -1;08926 -1;10363 -1;10647 -1;10632 -1;10881 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01133 P002.0680;04912 P002.0688;05225 P002.0654;05247 P002.0669;05893 P002.0655;08237 P002.0689;08355 P002.0658;08668 P002.0671;08926 P002.0659;08252 P002.0672;08690 P002.0662;08370 P002.0673;08948 P002.0663;10363 P002.0674;10632 P002.0666;10647 P002.0675;10881 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-752629) 33554432, degreeTerms% "01130 1;01131 -1;05107 -1;05531 -1;06099 -1;06451 -1;08252 -1;08370 -1;08690 -1;08948 -1;09525 -1;09651 -1;09636 -1;10238 -1;10363 -1;10647 -1;10632 -1;10881 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01131 P002.0680;05107 P002.0683;06099 P002.0660;05531 P002.0682;06451 P002.0661;08252 P002.0672;08690 P002.0662;08370 P002.0673;08948 P002.0663;09525 P002.0678;09636 P002.0664;09651 P002.0679;10238 P002.0665;10363 P002.0674;10632 P002.0666;10647 P002.0675;10881 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01130 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-414823) 33554432, degreeTerms% "01130 1;01132 -1;05077 -1;06079 -1;05509 -1;06422 -1;08237 -1;08668 -1;08355 -1;08926 -1;09525 -1;09651 -1;09636 -1;10238 -1;10363 -1;10647 -1;10632 -1;10881 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01132 P002.0680;05077 P002.0676;05509 P002.0656;06079 P002.0677;06422 P002.0657;08237 P002.0689;08355 P002.0658;08668 P002.0671;08926 P002.0659;09525 P002.0678;09636 P002.0664;09651 P002.0679;10238 P002.0665;10363 P002.0674;10632 P002.0666;10647 P002.0675;10881 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (56755) 33554432, degreeTerms% "00932 1;00939 -1;03852 -1;04148 -1;04171 -1;04662 -1;04878 -2;05731 -2;05776 -2;06907 -2;07353 -1;07946 -1;07977 -1;08194 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00939 P001.0523;03852 P001.0538;04148 P001.0539;04171 P001.0540;04662 P001.0541;04878 P001.0542;05731 P001.0543;05776 P001.0544;06907 P001.0545;04878 P001.0546;05731 P001.0547;05776 P001.0548;06907 P001.0549;07353 P001.0550;07946 P001.0551;07977 P001.0552;08194 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-300985) 67108864, degreeTerms% "00932 1;00935 -1;03990 -1;04148 -1;04582 -1;04662 -1;05530 -2;05731 -2;06707 -2;06907 -2;07746 -1;07946 -1;08104 -1;08194 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00935 P001.0523;03990 P001.0554;04148 P001.0539;04582 P001.0555;04662 P001.0541;05530 P001.0556;05731 P001.0543;06707 P001.0557;06907 P001.0545;05530 P001.0558;05731 P001.0547;06707 P001.0559;06907 P001.0549;07746 P001.0560;07946 P001.0551;08104 P001.0561;08194 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02224
end
