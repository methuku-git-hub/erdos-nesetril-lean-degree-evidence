module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R001
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (205) 32768, degreeTerms% "00048 1;00052 -1;00181 -1;00329 -1;00490 -1;00611 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00052 P001.0442;00181 P001.0444;00329 P001.0445;00490 P001.0446;00611 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7234239) 67108864, degreeTerms% "00184 1;00203 -1;00771 -1;01319 -1;01144 -1;02068 -1;01865 -1;02647 -1;02108 -1;03037 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00203 P001.0464;00771 P001.0452;01144 P001.0453;01319 P001.0454;02068 P001.0455;01865 P001.0456;02108 P001.0457;02647 P001.0458;03037 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3708461) 67108864, degreeTerms% "00184 1;00187 -1;01028 -1;01319 -1;01851 -1;02068 -1;02530 -1;02647 -1;02697 -1;03037 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00187 P001.0464;01028 P001.0460;01319 P001.0454;01851 P002.0640;02068 P001.0455;02530 P001.0462;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2493877) 67108864, degreeTerms% "00184 1;00193 -1;00787 -1;01144 -1;01851 -1;02068 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00193 P001.0464;00787 P002.0641;01144 P001.0453;01851 P002.0640;02068 P001.0455;01331 P001.0466;02108 P001.0457;02697 P001.0463;03037 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1873851) 33554432, degreeTerms% "00184 1;00185 -1;01040 -1;01865 -1;02530 -1;02647 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00185 P001.0464;01040 P001.0468;01865 P001.0456;01331 P001.0466;02108 P001.0457;02530 P001.0462;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1024663) 16777216, degreeTerms% "01021 1;01035 -1;03906 -1;05426 -1;04224 -1;06266 -1;05082 -1;08243 -1;05836 -1;08721 -1;06038 -1;09544 -1;06369 -1;09715 -1;08624 -1;09990 -1;08895 -1;10187 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01035 P001.0608;03906 P001.0609;04224 P001.0610;05082 P001.0611;05836 P001.0612;05426 P001.0613;06266 P001.0614;08243 P001.0615;08721 P001.0616;06038 P001.0617;06369 P001.0618;08624 P001.0619;08895 P001.0620;09544 P001.0621;09715 P001.0622;09990 P001.0623;10187 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (502505) 67108864, degreeTerms% "01021 1;01023 -1;04948 -1;05426 -1;05977 -1;06266 -1;07035 -1;08243 -1;08546 -1;08721 -1;09498 -1;09544 -1;09608 -1;09715 -1;09790 -1;09990 -1;10038 -1;10187 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01023 P001.0608;04948 P001.0637;05426 P001.0613;05977 R002.0693;06266 P001.0614;07035 P001.0634;08243 P001.0615;08546 P001.0628;08721 P001.0616;09498 P002.0643;09544 P001.0621;09608 P002.0642;09715 P001.0622;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-22631) 262144, degreeTerms% "01021 1;01030 -1;03956 -1;04224 -1;05977 -1;06266 -1;05179 -1;05836 -1;08546 -1;08721 -1;05472 -1;06369 -1;09608 -1;09715 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01030 P001.0608;03956 R002.0694;04224 P001.0610;05179 P001.0626;05836 P001.0612;05977 R002.0693;06266 P001.0614;08546 P001.0628;08721 P001.0616;05472 P001.0629;06369 P001.0618;08326 P001.0630;08895 P001.0620;09608 P002.0642;09715 P001.0622;10038 P001.0632;10187 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1030799) 67108864, degreeTerms% "01021 1;01026 -1;04716 -1;05082 -1;07035 -1;08243 -1;05179 -1;05836 -1;08546 -1;08721 -1;07053 -1;08624 -1;09790 -1;09990 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01026 P001.0608;04716 P001.0633;05082 P001.0611;05179 P001.0626;05836 P001.0612;07035 P001.0634;08243 P001.0615;08546 P001.0628;08721 P001.0616;07053 P001.0635;08624 P001.0619;08326 P001.0630;08895 P001.0620;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4274449) 33554432, degreeTerms% "01021 1;01022 -1;04963 -1;06038 -1;09498 -1;09544 -1;05472 -1;06369 -1;09608 -1;09715 -1;07053 -1;08624 -1;09790 -1;09990 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01022 P001.0608;04963 P002.0644;06038 P001.0617;05472 P001.0629;06369 P001.0618;07053 P001.0635;08624 P001.0619;08326 P001.0630;08895 P001.0620;09498 P002.0643;09544 P001.0621;09608 P002.0642;09715 P001.0622;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1098267) 33554432, degreeTerms% "04943 1;04949 -1;16245 -1;16898 -1;17016 -1;18440 -1;17993 -1;18454 -1;21905 -1;22532 -1;18202 -1;22154 -1;19026 -1;22719 -1;25622 -1;25748 -1;25992 -1;26553 -1;22041 -1;22169 -1;24684 -1;25769 -1;22669 -1;22743 -1;26537 -1;26592 -1;27404 -1;27436 -1;27496 -1;27596 -1;27550 -1;27605 -1;27676 -1;27718 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04949 R002.0695;16245 R002.0696;16898 R002.0697;17016 R002.0698;18440 R002.0699;17993 R002.0700;18454 R002.0701;21905 R002.0702;22532 R002.0703;18202 R002.0704;22154 R002.0705;19026 R002.0706;22719 R002.0707;25622 R002.0708;25748 R002.0709;25992 R002.0710;26553 R002.0711;22041 R002.0712;22169 R002.0713;24684 R002.0714;25769 R002.0715;22669 R002.0716;22743 R002.0717;26537 R002.0718;26592 R002.0719;27404 R002.0720;27436 R002.0721;27496 R002.0722;27596 R002.0723;27550 R002.0724;27605 R002.0725;27676 R002.0726;27718 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1707145) 33554432, degreeTerms% "04943 1;04948 -1;16255 -1;16898 -1;18010 -1;18440 -1;17027 -1;18454 -1;21917 -1;22532 -1;22029 -1;22154 -1;22655 -1;22719 -1;24699 -1;25748 -1;26498 -1;26553 -1;18212 -1;22169 -1;25633 -1;25769 -1;19046 -1;22743 -1;26023 -1;26592 -1;27416 -1;27436 -1;27541 -1;27596 -1;27505 -1;27605 -1;27685 -1;27718 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04948 R002.0695;16255 R002.0728;16898 R002.0697;18010 R002.0729;18440 R002.0699;17027 R002.0730;18454 R002.0701;21917 R002.0731;22532 R002.0703;22029 R002.0732;22154 R002.0705;22655 R002.0733;22719 R002.0707;24699 R002.0734;25748 R002.0709;26498 R002.0735;26553 R002.0711;18212 R002.0736;22169 R002.0713;25633 R002.0759;25769 R002.0715;19046 R002.0738;22743 R002.0717;26023 R002.0739;26592 R002.0719;27416 R002.0760;27436 R002.0721;27541 R002.0741;27596 R002.0723;27505 R002.0742;27605 R002.0725;27685 R002.0743;27718 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3125633) 67108864, degreeTerms% "04943 1;04947 -1;16689 -1;17016 -1;18010 -1;18440 -1;21786 -1;21905 -1;21917 -1;22532 -1;18921 -1;19026 -1;22655 -1;22719 -1;25959 -1;25992 -1;26498 -1;26553 -1;24474 -1;24684 -1;25633 -1;25769 -1;25977 -1;26537 -1;26023 -1;26592 -1;27462 -1;27496 -1;27541 -1;27596 -1;27627 -1;27676 -1;27685 -1;27718 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04947 R002.0695;16689 R002.0744;17016 R002.0698;18010 R002.0729;18440 R002.0699;21786 R002.0745;21905 R002.0702;21917 R002.0731;22532 R002.0703;18921 R002.0746;19026 R002.0706;22655 R002.0733;22719 R002.0707;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;24474 R002.0748;24684 R002.0714;25633 R002.0759;25769 R002.0715;25977 R002.0749;26537 R002.0718;26023 R002.0739;26592 R002.0719;27462 R002.0750;27496 R002.0722;27541 R002.0741;27596 R002.0723;27627 R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1648597) 67108864, degreeTerms% "04943 1;04946 -1;16678 -1;17993 -1;17027 -1;18454 -1;21786 -1;21905 -1;21917 -1;22532 -1;24466 -1;25622 -1;24699 -1;25748 -1;25959 -1;25992 -1;26498 -1;26553 -1;18932 -1;22669 -1;19046 -1;22743 -1;25977 -1;26537 -1;26023 -1;26592 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;27676 -1;27685 -1;27718 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04946 R002.0695;16678 R002.0752;17993 R002.0700;17027 R002.0730;18454 R002.0701;21786 R002.0745;21905 R002.0702;21917 R002.0731;22532 R002.0703;24466 R002.0753;25622 R002.0708;24699 R002.0734;25748 R002.0709;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;18932 R002.0754;22669 R002.0716;19046 R002.0738;22743 R002.0717;25977 R002.0749;26537 R002.0718;26023 R002.0739;26592 R002.0719;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (889949) 33554432, degreeTerms% "04943 1;04945 -1;17964 -1;18202 -1;22029 -1;22154 -1;18921 -1;19026 -1;22655 -1;22719 -1;24466 -1;25622 -1;24699 -1;25748 -1;25959 -1;25992 -1;26498 -1;26553 -1;27395 -1;27404 -1;27416 -1;27436 -1;27462 -1;27496 -1;27541 -1;27596 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;27676 -1;27685 -1;27718 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04945 R002.0695;17964 R002.0756;18202 R002.0704;22029 R002.0732;22154 R002.0705;18921 R002.0746;19026 R002.0706;22655 R002.0733;22719 R002.0707;24466 R002.0753;25622 R002.0708;24699 R002.0734;25748 R002.0709;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;27395 R002.0761;27404 R002.0720;27416 R002.0760;27436 R002.0721;27462 R002.0750;27496 R002.0722;27541 R002.0741;27596 R002.0723;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3024611) 67108864, degreeTerms% "04943 1;04944 -1;17968 -1;22041 -1;18212 -1;22169 -1;24474 -1;24684 -1;25633 -1;25769 -1;18932 -1;22669 -1;19046 -1;22743 -1;25977 -1;26537 -1;26023 -1;26592 -1;27395 -1;27404 -1;27416 -1;27436 -1;27462 -1;27496 -1;27541 -1;27596 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;27676 -1;27685 -1;27718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04944 R002.0695;17968 R002.0762;22041 R002.0712;18212 R002.0736;22169 R002.0713;24474 R002.0748;24684 R002.0714;25633 R002.0759;25769 R002.0715;18932 R002.0754;22669 R002.0716;19046 R002.0738;22743 R002.0717;25977 R002.0749;26537 R002.0718;26023 R002.0739;26592 R002.0719;27395 R002.0761;27404 R002.0720;27416 R002.0760;27436 R002.0721;27462 R002.0750;27496 R002.0722;27541 R002.0741;27596 R002.0723;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-313633) 8388608, degreeTerms% "00254 1;00255 -1;01069 -1;02551 -1;01399 -1;02758 -2;01924 -1;02185 -1;03079 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00255 P001.0451;01069 P001.0475;01399 P001.0454;01924 P001.0461;02185 P001.0455;02551 P001.0476;02758 P001.0458;02758 P001.0463;03079 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-313633) 8388608, degreeTerms% "00254 1;00255 -1;01069 -1;02551 -1;01924 -1;02758 -2;01399 -1;02185 -1;03079 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00255 P001.0451;01069 P001.0475;01399 P001.0454;01924 P001.0461;02185 P001.0455;02551 P001.0476;02758 P001.0458;02758 P001.0463;03079 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-54359) 8388608, degreeTerms% "00254 1;00260 -1;00847 -1;01399 -1;01924 -1;02758 -1;01262 -1;02185 -2;03079 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00260 P001.0451;00847 P001.0452;01262 P001.0453;01399 P001.0454;02185 P001.0455;01924 P001.0456;02185 P001.0457;02758 P001.0458;03079 P001.0459"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-54359) 8388608, degreeTerms% "00254 1;00260 -1;00847 -1;01924 -1;01399 -1;02758 -1;01262 -1;02185 -2;03079 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00260 P001.0451;00847 P001.0452;01262 P001.0453;01399 P001.0454;02185 P001.0455;01924 P001.0456;02185 P001.0457;02758 P001.0458;03079 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1772043) 8388608, degreeTerms% "01055 1;01057 -1;04953 -1;05433 -1;07029 -1;08271 -1;05984 -1;06280 -1;08565 -1;08756 -1;09506 -1;09563 -1;09779 -1;10004 -1;09594 -1;09727 -1;10017 -1;10199 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01057 P001.0608;04953 P001.0637;05433 P001.0613;05984 P001.0627;06280 P001.0614;07029 P001.0634;08271 P001.0615;08565 P001.0628;08756 P001.0616;09506 R001.0451;09563 P001.0621;09594 P002.0642;09727 P001.0622;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (177737) 2097152, degreeTerms% "01055 1;01069 -1;03918 -1;05433 -1;05096 -1;08271 -1;04240 -1;06280 -1;05852 -1;08756 -1;06013 -1;09563 -1;08583 -1;10004 -1;06320 -1;09727 -1;08790 -1;10199 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01069 P001.0608;03918 P001.0609;04240 P001.0610;05096 P001.0611;05852 P001.0612;05433 P001.0613;06280 P001.0614;08271 P001.0615;08756 P001.0616;06013 P001.0617;06320 P001.0618;08583 P001.0619;08790 P001.0620;09563 P001.0621;09727 P001.0622;10004 P001.0623;10199 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-427597) 16777216, degreeTerms% "01055 1;01060 -1;04723 -1;07029 -1;05096 -1;08271 -1;05151 -1;08565 -1;05852 -1;08756 -1;07067 -1;09779 -1;08583 -1;10004 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01060 P001.0608;04723 P001.0633;05096 P001.0611;05151 P001.0626;05852 P001.0612;07029 P001.0634;08271 P001.0615;08565 P001.0628;08756 P001.0616;07067 P001.0635;08583 P001.0619;08285 P001.0630;08790 P001.0620;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-9536319) 67108864, degreeTerms% "01055 1;01064 -1;03937 -1;05984 -1;04240 -1;06280 -1;05151 -1;08565 -1;05852 -1;08756 -1;05460 -1;09594 -1;06320 -1;09727 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01064 P001.0608;03937 P001.0625;04240 P001.0610;05151 P001.0626;05852 P001.0612;05984 P001.0627;06280 P001.0614;08565 P001.0628;08756 P001.0616;05460 P001.0629;06320 P001.0618;08285 P001.0630;08790 P001.0620;09594 P002.0642;09727 P001.0622;10017 P001.0632;10199 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (935707) 67108864, degreeTerms% "01055 1;01056 -1;04980 -1;09506 -1;06013 -1;09563 -1;07067 -1;09779 -1;08583 -1;10004 -1;05460 -1;09594 -1;06320 -1;09727 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01056 P001.0608;04980 P001.0639;06013 P001.0617;05460 P001.0629;06320 P001.0618;07067 P001.0635;08583 P001.0619;08285 P001.0630;08790 P001.0620;09506 R001.0451;09563 P001.0621;09594 P002.0642;09727 P001.0622;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (12113) 8388608, degreeTerms% "04950 1;04953 -1;16246 -1;16899 -1;17017 -1;18441 -2;17994 -1;21906 -1;22533 -1;18205 -1;22155 -2;19028 -1;22721 -2;25624 -1;25750 -2;25996 -1;26558 -2;22030 -1;24691 -1;22656 -1;26503 -1;27407 -1;27437 -1;27497 -1;27597 -2;27542 -1;27677 -1;27719 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04953 R002.0763;16246 R002.0696;16899 R002.0697;17017 R002.0698;18441 R002.0699;17994 R002.0700;18441 R002.0701;21906 R002.0702;22533 R002.0703;18205 R002.0704;22155 R002.0705;19028 R002.0706;22721 R002.0707;25624 R002.0708;25750 R002.0709;25996 R002.0710;26558 R002.0711;22030 R002.0712;22155 R002.0713;24691 R002.0714;25750 R002.0715;22656 R002.0716;22721 R002.0717;26503 R002.0718;26558 R002.0719;27407 R002.0720;27437 R002.0721;27497 R002.0722;27597 R002.0723;27542 R002.0724;27597 R002.0725;27677 R002.0726;27719 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (12113) 8388608, degreeTerms% "04950 1;04953 -1;16246 -1;16899 -1;17994 -1;18441 -2;17017 -1;21906 -1;22533 -1;22030 -1;22155 -2;22656 -1;22721 -2;24691 -1;25750 -2;26503 -1;26558 -2;18205 -1;25624 -1;19028 -1;25996 -1;27407 -1;27437 -1;27542 -1;27597 -2;27497 -1;27677 -1;27719 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04953 R002.0763;16246 R002.0696;16899 R002.0697;17017 R002.0698;18441 R002.0699;17994 R002.0700;18441 R002.0701;21906 R002.0702;22533 R002.0703;18205 R002.0704;22155 R002.0705;19028 R002.0706;22721 R002.0707;25624 R002.0708;25750 R002.0709;25996 R002.0710;26558 R002.0711;22030 R002.0712;22155 R002.0713;24691 R002.0714;25750 R002.0715;22656 R002.0716;22721 R002.0717;26503 R002.0718;26558 R002.0719;27407 R002.0720;27437 R002.0721;27497 R002.0722;27597 R002.0723;27542 R002.0724;27597 R002.0725;27677 R002.0726;27719 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (112205) 8388608, degreeTerms% "04950 1;04952 -1;16676 -1;17017 -1;17994 -1;18441 -1;21787 -1;21906 -2;22533 -1;18922 -1;19028 -1;22656 -1;22721 -1;25961 -2;25996 -2;26503 -2;26558 -2;24465 -1;24691 -1;25624 -1;25750 -1;27452 -1;27497 -1;27542 -1;27597 -1;27628 -1;27677 -2;27719 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04952 R002.0763;16676 R002.0744;17017 R002.0698;17994 R002.0729;18441 R002.0699;21787 R002.0745;21906 R002.0702;21906 R002.0731;22533 R002.0703;18922 R002.0746;19028 R002.0706;22656 R002.0733;22721 R002.0707;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;24465 R002.0748;24691 R002.0714;25624 R002.0759;25750 R002.0715;25961 R002.0749;26503 R002.0718;25996 R002.0739;26558 R002.0719;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27628 R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (112205) 8388608, degreeTerms% "04950 1;04952 -1;16676 -1;17994 -1;17017 -1;18441 -1;21787 -1;21906 -2;22533 -1;24465 -1;25624 -1;24691 -1;25750 -1;25961 -2;25996 -2;26503 -2;26558 -2;18922 -1;22656 -1;19028 -1;22721 -1;27452 -1;27542 -1;27497 -1;27597 -1;27628 -1;27677 -2;27719 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04952 R002.0763;16676 R002.0744;17017 R002.0698;17994 R002.0729;18441 R002.0699;21787 R002.0745;21906 R002.0702;21906 R002.0731;22533 R002.0703;18922 R002.0746;19028 R002.0706;22656 R002.0733;22721 R002.0707;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;24465 R002.0748;24691 R002.0714;25624 R002.0759;25750 R002.0715;25961 R002.0749;26503 R002.0718;25996 R002.0739;26558 R002.0719;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27628 R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1722985) 67108864, degreeTerms% "04950 1;04951 -1;17967 -1;18205 -1;22030 -1;22155 -1;18922 -1;19028 -1;22656 -1;22721 -1;24465 -1;25624 -1;24691 -1;25750 -1;25961 -1;25996 -1;26503 -1;26558 -1;27397 -1;27407 -2;27437 -1;27452 -2;27497 -2;27542 -2;27597 -2;27628 -1;27677 -2;27719 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04951 R002.0763;17967 R002.0756;18205 R002.0704;22030 R002.0732;22155 R002.0705;18922 R002.0746;19028 R002.0706;22656 R002.0733;22721 R002.0707;24465 R002.0753;25624 R002.0708;24691 R002.0734;25750 R002.0709;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;27397 R002.0765;27407 R002.0720;27407 R002.0740;27437 R002.0721;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27452 R002.0755;27542 R002.0724;27497 R002.0742;27597 R002.0725;27628 R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1722985) 67108864, degreeTerms% "04950 1;04951 -1;17967 -1;22030 -1;18205 -1;22155 -1;24465 -1;24691 -1;25624 -1;25750 -1;18922 -1;22656 -1;19028 -1;22721 -1;25961 -1;26503 -1;25996 -1;26558 -1;27397 -1;27407 -2;27437 -1;27452 -2;27497 -2;27542 -2;27597 -2;27628 -1;27677 -2;27719 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04951 R002.0763;17967 R002.0756;18205 R002.0704;22030 R002.0732;22155 R002.0705;18922 R002.0746;19028 R002.0706;22656 R002.0733;22721 R002.0707;24465 R002.0753;25624 R002.0708;24691 R002.0734;25750 R002.0709;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;27397 R002.0765;27407 R002.0720;27407 R002.0740;27437 R002.0721;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27452 R002.0755;27542 R002.0724;27497 R002.0742;27597 R002.0725;27628 R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-789245) 2097152, degreeTerms% "01095 1;01096 -1;04960 -1;05457 -1;07089 -1;08293 -1;06009 -1;06315 -1;08591 -1;08798 -1;09503 -1;09589 -1;09797 -1;10025 -1;09587 -1;09740 -1;10024 -1;10212 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01096 P001.0608;04960 P002.0644;06009 P001.0617;05457 P001.0629;06315 P001.0618;07089 P001.0635;08591 P001.0619;08293 R001.0461;08798 P001.0620;09503 P002.0643;09587 P001.0621;09589 P002.0642;09740 P001.0622;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-930229) 16777216, degreeTerms% "01095 1;01102 -1;03945 -1;05457 -1;05159 -1;08293 -1;04252 -1;06315 -1;05871 -1;08798 -1;06006 -1;09589 -1;08590 -1;10025 -1;06313 -1;09740 -1;08797 -1;10212 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01102 P001.0608;03945 P001.0625;04252 P001.0610;05159 P001.0626;05871 P001.0612;06006 P001.0627;06313 P001.0614;08590 P001.0628;08797 P001.0616;05457 P001.0629;06315 P001.0618;08293 R001.0461;08798 P001.0620;09589 P002.0642;09740 P001.0622;10025 P001.0632;10212 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7241755) 33554432, degreeTerms% "01095 1;01099 -1;04748 -1;07089 -1;05159 -1;08293 -1;05158 -1;08591 -1;05871 -1;08798 -1;07087 -1;09797 -1;08590 -1;10025 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01099 P001.0608;04748 P001.0633;05158 P001.0611;05159 P001.0626;05871 P001.0612;07087 P001.0634;08292 P001.0615;08590 P001.0628;08797 P001.0616;07089 P001.0635;08591 P001.0619;08293 R001.0461;08798 P001.0620;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-18282577) 33554432, degreeTerms% "01095 1;01103 -1;03944 -1;06009 -1;04252 -1;06315 -1;05158 -1;08591 -1;05871 -1;08798 -1;05455 -1;09587 -1;06313 -1;09740 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01103 P002.0645;03944 P001.0609;04252 P001.0610;05158 P001.0611;05871 P001.0612;05455 P002.0646;06313 P001.0614;08292 P001.0615;08797 P001.0616;06009 P001.0617;06315 P001.0618;08591 P001.0619;08798 P001.0620;09587 P001.0621;09740 P001.0622;10024 P001.0623;10212 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2281563) 33554432, degreeTerms% "01095 1;01097 -1;04956 -1;09503 -1;06006 -1;09589 -1;07087 -1;09797 -1;08590 -1;10025 -1;05455 -1;09587 -1;06313 -1;09740 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01097 P002.0645;04956 P002.0649;05455 P002.0646;06006 P001.0627;06313 P001.0614;07087 P001.0634;08292 P001.0615;08590 P001.0628;08797 P001.0616;09503 P002.0643;09587 P001.0621;09589 P002.0642;09740 P001.0622;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (965453) 16777216, degreeTerms% "04954 1;04960 -1;16247 -1;16901 -1;17020 -1;18443 -1;17995 -1;18447 -1;21907 -1;22534 -1;18203 -1;22158 -1;19031 -1;22725 -1;25623 -1;25751 -1;25998 -1;26559 -1;22035 -1;22161 -1;24694 -1;25757 -1;22661 -1;22728 -1;26511 -1;26566 -1;27409 -1;27438 -1;27498 -1;27598 -1;27546 -1;27601 -1;27678 -1;27720 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04960 R002.0695;16247 R002.0696;16901 R002.0697;17020 R002.0698;18443 R002.0699;17995 R002.0700;18447 R002.0701;21907 R002.0702;22534 R002.0703;18203 R002.0704;22158 R002.0705;19031 R002.0706;22725 R002.0707;25623 R002.0708;25751 R002.0709;25998 R002.0710;26559 R002.0711;22035 R002.0712;22161 R002.0713;24694 R002.0714;25757 R002.0715;22661 R002.0716;22728 R002.0717;26511 R002.0718;26566 R002.0719;27409 R002.0720;27438 R002.0721;27498 R002.0722;27598 R002.0723;27546 R002.0724;27601 R002.0725;27678 R002.0726;27720 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-616371) 67108864, degreeTerms% "04954 1;04959 -1;16251 -1;16901 -1;18005 -1;18443 -1;17022 -1;18447 -1;21912 -1;22534 -1;22032 -1;22158 -1;22659 -1;22725 -1;24685 -1;25751 -1;26504 -1;26559 -1;18208 -1;22161 -1;25629 -1;25757 -1;19034 -1;22728 -1;26003 -1;26566 -1;27412 -1;27438 -1;27543 -1;27598 -1;27501 -1;27601 -1;27681 -1;27720 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04959 R002.0695;16251 R002.0728;16901 R002.0697;18005 R002.0729;18443 R002.0699;17022 R002.0730;18447 R002.0701;21912 R002.0731;22534 R002.0703;22032 R002.0732;22158 R002.0705;22659 R002.0733;22725 R002.0707;24685 R002.0734;25751 R002.0709;26504 R002.0735;26559 R002.0711;18208 R002.0736;22161 R002.0713;25629 R002.0737;25757 R002.0715;19034 R002.0738;22728 R002.0717;26003 R002.0739;26566 R002.0719;27412 R002.0740;27438 R002.0721;27543 R002.0741;27598 R002.0723;27501 R002.0742;27601 R002.0725;27681 R002.0743;27720 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (477177) 67108864, degreeTerms% "04954 1;04958 -1;16690 -1;17020 -1;18005 -1;18443 -1;21788 -1;21907 -1;21912 -1;22534 -1;18924 -1;19031 -1;22659 -1;22725 -1;25963 -1;25998 -1;26504 -1;26559 -1;24478 -1;24694 -1;25629 -1;25757 -1;25966 -1;26511 -1;26003 -1;26566 -1;27463 -1;27498 -1;27543 -1;27598 -1;27629 -1;27678 -1;27681 -1;27720 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04958 R002.0695;16690 R002.0744;17020 R002.0698;18005 R002.0729;18443 R002.0699;21788 R002.0745;21907 R002.0702;21912 R002.0731;22534 R002.0703;18924 R002.0746;19031 R002.0706;22659 R002.0733;22725 R002.0707;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;24478 R002.0748;24694 R002.0714;25629 R002.0737;25757 R002.0715;25966 R002.0749;26511 R002.0718;26003 R002.0739;26566 R002.0719;27463 R002.0750;27498 R002.0722;27543 R002.0741;27598 R002.0723;27629 R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1930795) 33554432, degreeTerms% "04954 1;04957 -1;16677 -1;17995 -1;17022 -1;18447 -1;21788 -1;21907 -1;21912 -1;22534 -1;24464 -1;25623 -1;24685 -1;25751 -1;25963 -1;25998 -1;26504 -1;26559 -1;18926 -1;22661 -1;19034 -1;22728 -1;25966 -1;26511 -1;26003 -1;26566 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;27678 -1;27681 -1;27720 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04957 R002.0695;16677 R002.0752;17995 R002.0700;17022 R002.0730;18447 R002.0701;21788 R002.0745;21907 R002.0702;21912 R002.0731;22534 R002.0703;24464 R002.0753;25623 R002.0708;24685 R002.0734;25751 R002.0709;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;18926 R002.0754;22661 R002.0716;19034 R002.0738;22728 R002.0717;25966 R002.0749;26511 R002.0718;26003 R002.0739;26566 R002.0719;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1103381) 33554432, degreeTerms% "04954 1;04956 -1;17965 -1;18203 -1;22032 -1;22158 -1;18924 -1;19031 -1;22659 -1;22725 -1;24464 -1;25623 -1;24685 -1;25751 -1;25963 -1;25998 -1;26504 -1;26559 -1;27396 -1;27409 -1;27412 -1;27438 -1;27463 -1;27498 -1;27543 -1;27598 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;27678 -1;27681 -1;27720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04956 R002.0695;17965 R002.0756;18203 R002.0704;22032 R002.0732;22158 R002.0705;18924 R002.0746;19031 R002.0706;22659 R002.0733;22725 R002.0707;24464 R002.0753;25623 R002.0708;24685 R002.0734;25751 R002.0709;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;27396 R002.0757;27409 R002.0720;27412 R002.0740;27438 R002.0721;27463 R002.0750;27498 R002.0722;27543 R002.0741;27598 R002.0723;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (187233) 67108864, degreeTerms% "04954 1;04955 -1;17971 -1;22035 -1;18208 -1;22161 -1;24478 -1;24694 -1;25629 -1;25757 -1;18926 -1;22661 -1;19034 -1;22728 -1;25966 -1;26511 -1;26003 -1;26566 -1;27396 -1;27409 -1;27412 -1;27438 -1;27463 -1;27498 -1;27543 -1;27598 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;27678 -1;27681 -1;27720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04955 R002.0695;17971 R002.0758;22035 R002.0712;18208 R002.0736;22161 R002.0713;24478 R002.0748;24694 R002.0714;25629 R002.0737;25757 R002.0715;18926 R002.0754;22661 R002.0716;19034 R002.0738;22728 R002.0717;25966 R002.0749;26511 R002.0718;26003 R002.0739;26566 R002.0719;27396 R002.0757;27409 R002.0720;27412 R002.0740;27438 R002.0721;27463 R002.0750;27498 R002.0722;27543 R002.0741;27598 R002.0723;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 -1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00053 P001.0599;00191 P001.0444;00339 P001.0445;00493 P001.0446;00614 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 -1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-9664979) 33554432, degreeTerms% "00052 1;00060 -1;00147 -1;00339 -2;00614 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00060 P001.0442;00147 P001.0448;00339 P001.0445;00339 P001.0449;00614 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (285075) 8388608, degreeTerms% "00185 1;00186 -1;01047 -1;02531 -1;01341 -1;02703 -1;01871 -1;02648 -1;02111 -1;03038 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00186 P001.0464;01047 P001.0468;01871 P001.0456;01341 P001.0466;02111 P001.0457;02531 P001.0462;02648 P001.0458;02703 P001.0463;03038 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (407019) 67108864, degreeTerms% "00185 1;00188 -1;01029 -1;02531 -1;01852 -1;02703 -1;01320 -1;02648 -1;02069 -1;03038 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00188 P001.0464;01029 P001.0460;01320 P001.0454;01852 P002.0640;02069 P001.0455;02531 P001.0462;02648 P001.0458;02703 P001.0463;03038 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-49465) 33554432, degreeTerms% "00185 1;00194 -1;00791 -1;01341 -1;01852 -1;02703 -1;01145 -1;02111 -1;02069 -1;03038 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00194 P001.0464;00791 P002.0641;01145 P001.0453;01852 P002.0640;02069 P001.0455;01341 P001.0466;02111 P001.0457;02703 P001.0463;03038 P001.0459"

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

end EN.Certificate.ReplayDegreeRows.Rows04576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-508849) 67108864, degreeTerms% "00185 1;00204 -1;00773 -1;01871 -1;01320 -1;02648 -1;01145 -1;02111 -1;02069 -1;03038 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00204 P001.0464;00773 P001.0452;01145 P001.0453;01320 P001.0454;02069 P001.0455;01871 P001.0456;02111 P001.0457;02648 P001.0458;03038 P001.0459"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-579867) 16777216, degreeTerms% "01019 1;01020 -1;04967 -1;05475 -1;07055 -1;08329 -1;06041 -1;06371 -1;08625 -1;08896 -1;09497 -1;09609 -1;09789 -1;10039 -1;09542 -1;09714 -1;09989 -1;10186 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01020 P001.0608;04967 P002.0644;06041 P001.0617;05475 P001.0629;06371 P001.0618;07055 P001.0635;08625 P001.0619;08329 P001.0630;08896 P001.0620;09497 P005.1611;09542 P001.0621;09609 P001.0631;09714 P001.0622;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-26889) 33554432, degreeTerms% "01019 1;01029 -1;03957 -1;05475 -1;05180 -1;08329 -1;04223 -1;06371 -1;05835 -1;08896 -1;05975 -1;09609 -1;08545 -1;10039 -1;06264 -1;09714 -1;08720 -1;10186 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01029 P001.0608;03957 P001.0625;04223 P001.0610;05180 P001.0626;05835 P001.0612;05975 P001.0627;06264 P001.0614;08545 P001.0628;08720 P001.0616;05475 P001.0629;06371 P001.0618;08329 P001.0630;08896 P001.0620;09609 P001.0631;09714 P001.0622;10039 P001.0632;10186 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1364717) 67108864, degreeTerms% "01019 1;01025 -1;04715 -1;07055 -1;05180 -1;08329 -1;05081 -1;08625 -1;05835 -1;08896 -1;07033 -1;09789 -1;08545 -1;10039 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01025 P001.0608;04715 P001.0633;05081 P001.0611;05180 P001.0626;05835 P001.0612;07033 P001.0634;08240 P001.0615;08545 P001.0628;08720 P001.0616;07055 P001.0635;08625 P001.0619;08329 P001.0630;08896 P001.0620;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2292665) 33554432, degreeTerms% "01019 1;01034 -1;03905 -1;06041 -1;04223 -1;06371 -1;05081 -1;08625 -1;05835 -1;08896 -1;05422 -1;09542 -1;06264 -1;09714 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01034 P001.0608;03905 P001.0609;04223 P001.0610;05081 P001.0611;05835 P001.0612;05422 P001.0613;06264 P001.0614;08240 P001.0615;08720 P001.0616;06041 P001.0617;06371 P001.0618;08625 P001.0619;08896 P001.0620;09542 P001.0621;09714 P001.0622;09989 P001.0623;10186 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4435411) 67108864, degreeTerms% "01019 1;01022 -1;04944 -1;09497 -1;05975 -1;09609 -1;07033 -1;09789 -1;08545 -1;10039 -1;05422 -1;09542 -1;06264 -1;09714 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01022 P001.0608;04944 P001.0637;05422 P001.0613;05975 P001.0627;06264 P001.0614;07033 P001.0634;08240 P001.0615;08545 P001.0628;08720 P001.0616;09497 P005.1611;09542 P001.0621;09609 P001.0631;09714 P001.0622;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-88911) 4194304, degreeTerms% "00181 1;00191 -1;00790 -1;01340 -1;01142 -1;02110 -1;01849 -1;02702 -1;02066 -1;03035 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00191 P001.0464;00790 P001.0465;01142 P001.0453;01849 P001.0461;02066 P001.0455;01340 P001.0466;02110 P001.0457;02702 P001.0463;03035 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-846751) 67108864, degreeTerms% "00181 1;00182 -1;01046 -1;01340 -1;01870 -1;02110 -1;02527 -1;02702 -1;02642 -1;03035 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00182 P001.0464;01046 P001.0468;01870 P001.0456;01340 P001.0466;02110 P001.0457;02527 P001.0462;02642 P001.0458;02702 P001.0463;03035 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2153603) 16777216, degreeTerms% "00181 1;00201 -1;00768 -1;01142 -1;01870 -1;02110 -1;01310 -1;02066 -1;02642 -1;03035 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00201 P001.0464;00768 P001.0452;01142 P001.0453;01310 P001.0454;02066 P001.0455;01870 P001.0456;02110 P001.0457;02642 P001.0458;03035 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2239817) 33554432, degreeTerms% "00181 1;00185 -1;01019 -1;01849 -1;02527 -1;02702 -1;01310 -1;02066 -1;02642 -1;03035 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00185 P001.0464;01019 P001.0460;01310 P001.0454;01849 P001.0461;02066 P001.0455;02527 P001.0462;02642 P001.0458;02702 P001.0463;03035 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-383649) 67108864, degreeTerms% "01040 1;01047 -1;03912 -1;05447 -1;04230 -1;06287 -1;05089 -1;08257 -1;05842 -1;08749 -1;05988 -1;09570 -1;06285 -1;09721 -1;08557 -1;09997 -1;08748 -1;10193 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01047 P001.0608;03912 P001.0625;04230 P001.0610;05089 P001.0626;05842 P001.0612;05988 P001.0627;06285 P001.0614;08557 P001.0628;08748 P001.0616;05447 P004.1599;06287 P001.0618;08257 P001.0630;08749 P001.0620;09570 P002.0642;09721 P001.0622;09997 P001.0632;10193 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3391943) 67108864, degreeTerms% "01040 1;01041 -1;04966 -1;05447 -1;05990 -1;06287 -1;07022 -1;08257 -1;08558 -1;08749 -1;09499 -1;09570 -1;09568 -1;09721 -1;09768 -1;09997 -1;09996 -1;10193 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01041 P001.0608;04966 P001.0639;05990 R002.0766;05447 P004.1599;06287 P001.0618;07022 P001.0635;08558 P001.0619;08257 P001.0630;08749 P001.0620;09499 P001.0638;09568 P001.0621;09570 P002.0642;09721 P001.0622;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3070791) 67108864, degreeTerms% "01040 1;01048 -1;03911 -1;04230 -1;05990 -1;06287 -1;05088 -1;05842 -1;08558 -1;08749 -1;05443 -1;06285 -1;09568 -1;09721 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01048 P002.0645;03911 P004.1592;04230 P001.0610;05088 P001.0611;05842 P001.0612;05443 P001.0613;06285 P001.0614;08254 P001.0615;08748 P001.0616;05990 R002.0766;06287 P001.0618;08558 P001.0619;08749 P001.0620;09568 P001.0621;09721 P001.0622;09996 P001.0623;10193 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-338207) 16777216, degreeTerms% "01040 1;01044 -1;04703 -1;05089 -1;07022 -1;08257 -1;05088 -1;05842 -1;08558 -1;08749 -1;07020 -1;08557 -1;09768 -1;09997 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01044 P001.0608;04703 P001.0633;05088 P001.0611;05089 P001.0626;05842 P001.0612;07020 P001.0634;08254 P001.0615;08557 P001.0628;08748 P001.0616;07022 P001.0635;08558 P001.0619;08257 P001.0630;08749 P001.0620;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32297) 8388608, degreeTerms% "01040 1;01042 -1;04962 -1;05988 -1;09499 -1;09570 -1;05443 -1;06285 -1;09568 -1;09721 -1;07020 -1;08557 -1;09768 -1;09997 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01042 P002.0645;04962 P001.0637;05443 P001.0613;05988 P001.0627;06285 P001.0614;07020 P001.0634;08254 P001.0615;08557 P001.0628;08748 P001.0616;09499 P001.0638;09568 P001.0621;09570 P002.0642;09721 P001.0622;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (44453) 1048576, degreeTerms% "04961 1;04967 -1;16248 -1;16902 -1;17018 -1;18445 -1;17996 -1;18456 -1;21908 -1;22537 -1;18206 -1;22156 -1;19029 -1;22722 -1;25626 -1;25754 -1;25997 -1;26560 -1;22040 -1;22167 -1;24693 -1;25772 -1;22667 -1;22740 -1;26538 -1;26593 -1;27408 -1;27439 -1;27499 -1;27599 -1;27551 -1;27606 -1;27679 -1;27721 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04967 R002.0695;16248 R002.0696;16902 R002.0697;17018 R002.0698;18445 R002.0699;17996 R002.0700;18456 R002.0701;21908 R002.0702;22537 R002.0703;18206 R002.0704;22156 R002.0705;19029 R002.0706;22722 R002.0707;25626 R002.0708;25754 R002.0709;25997 R002.0710;26560 R002.0711;22040 R002.0712;22167 R002.0713;24693 R002.0714;25772 R002.0715;22667 R002.0716;22740 R002.0717;26538 R002.0718;26593 R002.0719;27408 R002.0720;27439 R002.0721;27499 R002.0722;27599 R002.0723;27551 R002.0724;27606 R002.0725;27679 R002.0726;27721 R002.0727"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows04592
end
