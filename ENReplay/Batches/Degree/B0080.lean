module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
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
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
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
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P014
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-19547125) 67108864, degreeTerms% "00426 1;00432 -1;01223 -1;01642 -1;02171 -1;02378 -1;02676 -1;02980 -1;03249 -1;03495 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00432 P001.0481;01223 P001.0531;01642 P001.0524;02171 P001.0532;02378 P001.0526;02676 P001.0573;02980 P001.0528;03249 P001.0534;03495 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2338553) 33554432, degreeTerms% "00426 1;00427 -1;01888 -1;02480 -1;02685 -1;02989 -1;02676 -1;02980 -1;03249 -1;03495 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00427 P001.0481;01888 P001.0537;02480 P001.0577;02676 P001.0573;02980 P001.0528;02685 P001.0536;02989 P001.0570;03249 P001.0534;03495 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2017121) 67108864, degreeTerms% "01218 1;01228 -1;04039 -1;05634 -1;04302 -1;06574 -1;05348 -1;08426 -1;05935 -1;09016 -1;06119 -1;09688 -1;06530 -1;10267 -1;08741 -1;10693 -1;08996 -1;10911 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01228 P002.0680;04039 P002.0681;04302 P002.0653;05348 P002.0669;05935 P002.0655;06119 P002.0677;06530 P002.0657;08741 P002.0671;08996 P002.0659;05634 P002.0682;06574 P002.0661;08426 P002.0673;09016 P002.0663;09688 P002.0679;10267 P002.0693;10693 P002.0675;10911 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-148115) 33554432, degreeTerms% "01218 1;01219 -1;05169 -1;05634 -1;06153 -1;06574 -1;08281 -1;08426 -1;08777 -1;09016 -1;09556 -1;09688 -1;09693 -1;10267 -1;10393 -1;10693 -1;10678 -1;10911 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01219 P002.0680;05169 P002.0683;06153 R002.0853;05634 P002.0682;06574 P002.0661;08281 P002.0672;08777 P002.0662;08426 P002.0673;09016 P002.0663;09556 P002.0694;09693 P002.0686;09688 P002.0679;10267 P002.0693;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1945529) 67108864, degreeTerms% "01218 1;01233 -1;04018 -1;04302 -1;06153 -1;06574 -1;05291 -1;05935 -1;08777 -1;09016 -1;05596 -1;06530 -1;09693 -1;10267 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01233 P002.0680;04018 P005.1672;04302 P002.0653;05291 P002.0654;05935 P002.0655;05596 P002.0656;06530 P002.0657;08412 P002.0658;08996 P002.0659;06153 R002.0853;06574 P002.0661;08777 P002.0662;09016 P002.0663;09693 P002.0686;10267 P002.0693;10678 P002.0666;10911 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1035719) 33554432, degreeTerms% "01218 1;01224 -1;04922 -1;05348 -1;08281 -1;08426 -1;05291 -1;05935 -1;08777 -1;09016 -1;08261 -1;08741 -1;10393 -1;10693 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01224 P002.0680;04922 P002.0688;05291 P002.0654;05348 P002.0669;05935 P002.0655;08261 P002.0689;08412 P002.0658;08741 P002.0671;08996 P002.0659;08281 P002.0672;08777 P002.0662;08426 P002.0673;09016 P002.0663;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1754443) 67108864, degreeTerms% "01218 1;01221 -1;05123 -1;06119 -1;09556 -1;09688 -1;05596 -1;06530 -1;09693 -1;10267 -1;08261 -1;08741 -1;10393 -1;10693 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01221 P002.0680;05123 P002.0676;05596 P002.0656;06119 P002.0677;06530 P002.0657;08261 P002.0689;08412 P002.0658;08741 P002.0671;08996 P002.0659;09556 P002.0694;09693 P002.0686;09688 P002.0679;10267 P002.0693;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3060325) 67108864, degreeTerms% "05164 1;05170 -1;16297 -1;16958 -1;17047 -1;18541 -1;18143 -1;18876 -1;21976 -1;22598 -1;18239 -1;22207 -1;19080 -1;22784 -1;25683 -1;25898 -1;26046 -1;26810 -1;24167 -1;24233 -1;24732 -1;26453 -1;26535 -1;26645 -1;28128 -1;28249 -1;27431 -1;28306 -1;27740 -1;28426 -1;28526 -1;28647 -1;28768 -1;28912 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05170 R002.0854;16297 R002.0855;16958 R002.0856;17047 R002.0857;18541 R002.0858;18143 R002.0859;18876 R002.0860;21976 R002.0861;22598 R002.0862;18239 R002.0863;22207 R002.0864;19080 R002.0865;22784 R002.0866;25683 R002.0867;25898 R002.0868;26046 R002.0869;26810 R002.0870;24167 R002.0871;24233 R002.0872;24732 R002.0873;26453 R002.0874;26535 R002.0875;26645 R002.0876;28128 R002.0877;28249 R002.0878;27431 R002.0879;28306 R002.0880;27740 R002.0881;28426 R002.0882;28526 R002.0883;28647 R002.0884;28768 R002.0885;28912 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3134003) 67108864, degreeTerms% "05164 1;05169 -1;16435 -1;16958 -1;18403 -1;18541 -1;18462 -1;18876 -1;22541 -1;22598 -1;22065 -1;22207 -1;22693 -1;22784 -1;25851 -1;25898 -1;26744 -1;26810 -1;22170 -1;24233 -1;25771 -1;26453 -1;26094 -1;26645 -1;28183 -1;28249 -1;28275 -1;28306 -1;28360 -1;28426 -1;28581 -1;28647 -1;28834 -1;28912 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05169 R002.0854;16435 R002.0887;16958 R002.0856;18403 R002.0888;18541 R002.0858;18462 R002.0889;18876 R002.0860;22541 R002.0890;22598 R002.0862;22065 R002.0891;22207 R002.0864;22693 R002.0892;22784 R002.0866;25851 R002.0920;25898 R002.0868;26744 R002.0894;26810 R002.0870;22170 R002.0895;24233 R002.0872;25771 R002.0896;26453 R002.0874;26094 R002.0897;26645 R002.0876;28183 R002.0898;28249 R002.0878;28275 R002.0899;28306 R002.0880;28360 R002.0900;28426 R002.0882;28581 R002.0901;28647 R002.0884;28834 R002.0902;28912 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1955745) 67108864, degreeTerms% "05164 1;05168 -1;16710 -1;17047 -1;18403 -1;18541 -1;21840 -1;21976 -1;22541 -1;22598 -1;18951 -1;19080 -1;22693 -1;22784 -1;26002 -1;26046 -1;26744 -1;26810 -1;24502 -1;24732 -1;25771 -1;26453 -1;28094 -1;28128 -1;28183 -1;28249 -1;27490 -1;27740 -1;28360 -1;28426 -1;28702 -1;28768 -1;28834 -1;28912 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05168 R002.0854;16710 R002.0903;17047 R002.0857;18403 R002.0888;18541 R002.0858;21840 R002.0904;21976 R002.0861;22541 R002.0890;22598 R002.0862;18951 R002.0905;19080 R002.0865;22693 R002.0892;22784 R002.0866;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;24502 R002.0907;24732 R002.0873;25771 R002.0896;26453 R002.0874;28094 R002.0908;28128 R002.0877;28183 R002.0898;28249 R002.0878;27490 R002.0909;27740 R002.0881;28360 R002.0900;28426 R002.0882;28702 R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2163745) 33554432, degreeTerms% "05164 1;05167 -1;17932 -1;18143 -1;18462 -1;18876 -1;21840 -1;21976 -1;22541 -1;22598 -1;25630 -1;25683 -1;25851 -1;25898 -1;26002 -1;26046 -1;26744 -1;26810 -1;25976 -1;26535 -1;26094 -1;26645 -1;28094 -1;28128 -1;28183 -1;28249 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;28768 -1;28834 -1;28912 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05167 R002.0854;17932 R002.0930;18143 R002.0859;18462 R002.0889;18876 R002.0860;21840 R002.0904;21976 R002.0861;22541 R002.0890;22598 R002.0862;25630 R002.0912;25683 R002.0867;25851 R002.0920;25898 R002.0868;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;25976 R002.0913;26535 R002.0875;26094 R002.0897;26645 R002.0876;28094 R002.0908;28128 R002.0877;28183 R002.0898;28249 R002.0878;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1558899) 33554432, degreeTerms% "05164 1;05166 -1;18008 -1;18239 -1;22065 -1;22207 -1;18951 -1;19080 -1;22693 -1;22784 -1;25630 -1;25683 -1;25851 -1;25898 -1;26002 -1;26046 -1;26744 -1;26810 -1;27406 -1;27431 -1;28275 -1;28306 -1;27490 -1;27740 -1;28360 -1;28426 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;28768 -1;28834 -1;28912 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05166 R002.0854;18008 R002.0915;18239 R002.0863;22065 R002.0891;22207 R002.0864;18951 R002.0905;19080 R002.0865;22693 R002.0892;22784 R002.0866;25630 R002.0912;25683 R002.0867;25851 R002.0920;25898 R002.0868;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;27406 R002.0916;27431 R002.0879;28275 R002.0899;28306 R002.0880;27490 R002.0909;27740 R002.0881;28360 R002.0900;28426 R002.0882;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-814211) 16777216, degreeTerms% "05164 1;05165 -1;21790 -1;24167 -1;22170 -1;24233 -1;24502 -1;24732 -1;25771 -1;26453 -1;25976 -1;26535 -1;26094 -1;26645 -1;28094 -1;28128 -1;28183 -1;28249 -1;27406 -1;27431 -1;28275 -1;28306 -1;27490 -1;27740 -1;28360 -1;28426 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;28768 -1;28834 -1;28912 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05165 R002.0854;21790 R002.0921;24167 R002.0871;22170 R002.0895;24233 R002.0872;24502 R002.0907;24732 R002.0873;25771 R002.0896;26453 R002.0874;25976 R002.0913;26535 R002.0875;26094 R002.0897;26645 R002.0876;28094 R002.0908;28128 R002.0877;28183 R002.0898;28249 R002.0878;27406 R002.0916;27431 R002.0879;28275 R002.0899;28306 R002.0880;27490 R002.0909;27740 R002.0881;28360 R002.0900;28426 R002.0882;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1851795) 33554432, degreeTerms% "00403 1;00406 -1;01249 -1;02632 -1;01628 -1;02936 -1;02156 -1;03222 -1;02365 -1;03468 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00406 P001.0481;01249 P001.0535;01628 P001.0525;02156 P001.0532;02365 P002.0685;02632 P001.0536;02936 P001.0570;03222 P001.0534;03468 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-299917) 16777216, degreeTerms% "00403 1;00404 -1;01845 -1;02632 -1;02429 -1;02936 -1;02624 -1;03222 -1;02928 -1;03468 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00404 P001.0481;01845 P001.0537;02429 P001.0577;02624 P001.0573;02928 P001.0528;02632 P001.0536;02936 P001.0570;03222 P001.0534;03468 P001.0530"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2095757) 67108864, degreeTerms% "00403 1;00415 -1;00949 -1;01628 -1;02429 -1;02936 -1;01624 -1;02365 -1;02928 -1;03468 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00415 P001.0481;00949 P001.0523;01624 P002.0684;01628 P001.0525;02365 P002.0685;02429 P001.0577;02928 P001.0528;02936 P001.0570;03468 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-97873) 2097152, degreeTerms% "00403 1;00409 -1;01245 -1;02156 -1;02624 -1;03222 -1;01624 -1;02365 -1;02928 -1;03468 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00409 P001.0481;01245 P001.0572;01624 P002.0684;02156 P001.0532;02365 P002.0685;02624 P001.0573;02928 P001.0528;03222 P001.0534;03468 P001.0530"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-78963) 33554432, degreeTerms% "01835 1;01837 -1;05177 -1;06212 -1;07133 -1;08660 -1;08542 -1;09092 -1;11945 -1;12021 -1;09539 -1;12548 -1;09909 -1;12676 -1;12798 -1;12962 -1;13107 -1;13321 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01837 P002.0921;05177 P002.0956;06212 P002.0926;07133 P002.0940;08660 P002.0927;08542 P002.0948;09092 P002.0928;11945 R002.0932;12021 P002.0929;09539 P002.0952;12548 P002.0954;09909 P002.0944;12676 P002.0935;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (463907) 67108864, degreeTerms% "01835 1;01845 -1;04494 -1;06212 -1;06072 -1;08660 -1;06210 -1;09092 -1;08658 -1;12021 -1;12320 -1;12548 -1;12373 -1;12676 -1;12546 -1;12962 -1;12672 -1;13321 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01845 P002.0921;04494 P002.0922;06072 P002.0923;06210 P002.0924;08658 P002.0925;06212 P002.0926;08660 P002.0927;09092 P002.0928;12021 P002.0929;12320 P002.0955;12373 P002.0931;12546 P002.0932;12672 P002.0933;12548 P002.0954;12676 P002.0935;12962 P002.0936;13321 P002.0937"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (573563) 67108864, degreeTerms% "01835 1;01841 -1;04754 -1;07133 -1;06072 -1;08660 -1;07130 -1;11945 -1;08658 -1;12021 -1;07249 -1;09909 -1;12373 -1;12676 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01841 P002.0921;04754 P002.0938;06072 P002.0923;07130 R002.0933;08658 P002.0925;07133 P002.0940;08660 P002.0927;11945 R002.0932;12021 P002.0929;07249 P002.0942;12373 P002.0931;09905 P002.0943;12672 P002.0933;09909 P002.0944;12676 P002.0935;13107 P002.0945;13321 P002.0937"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-279391) 8388608, degreeTerms% "01835 1;01838 -1;05174 -1;08542 -1;06210 -1;09092 -1;07130 -1;11945 -1;08658 -1;12021 -1;09535 -1;12798 -1;12546 -1;12962 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01838 P002.0921;05174 P002.0947;06210 P002.0924;07130 R002.0933;08658 P002.0925;08542 P002.0948;09092 P002.0928;11945 R002.0932;12021 P002.0929;09535 P002.0949;12546 P002.0932;09905 P002.0943;12672 P002.0933;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (357393) 67108864, degreeTerms% "01835 1;01836 -1;06054 -1;09539 -1;12320 -1;12548 -1;07249 -1;09909 -1;12373 -1;12676 -1;09535 -1;12798 -1;12546 -1;12962 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01836 P002.0921;06054 P002.0951;12320 P002.0955;07249 P002.0942;12373 P002.0931;09535 P002.0949;12546 P002.0932;09905 P002.0943;12672 P002.0933;09539 P002.0952;12548 P002.0954;09909 P002.0944;12676 P002.0935;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (676213) 33554432, degreeTerms% "01239 1;01249 -1;04064 -1;05648 -1;04309 -1;06616 -1;05390 -1;08467 -1;05949 -1;09077 -1;06138 -1;09709 -1;06551 -1;10249 -1;08762 -1;10721 -1;09003 -1;10918 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01249 P002.0680;04064 P002.0681;04309 P002.0653;05390 P002.0669;05949 P002.0655;06138 P002.0677;06551 P002.0657;08762 P002.0671;09003 P002.0659;05648 P002.0682;06616 P002.0661;08467 P002.0673;09077 P002.0663;09709 P002.0679;10249 P002.0665;10721 P002.0675;10918 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (561223) 67108864, degreeTerms% "01239 1;01240 -1;05176 -1;05648 -1;06166 -1;06616 -1;08315 -1;08467 -1;08868 -1;09077 -1;09536 -1;09709 -1;09668 -1;10249 -1;10400 -1;10721 -1;10685 -1;10918 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01240 P002.0680;05176 P002.0683;06166 P002.0660;05648 P002.0682;06616 P002.0661;08315 P002.0672;08868 P002.0662;08467 P002.0673;09077 P002.0663;09536 P002.0678;09668 P002.0664;09709 P002.0679;10249 P002.0665;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (9993) 524288, degreeTerms% "01239 1;01254 -1;04025 -1;04309 -1;06166 -1;06616 -1;05340 -1;05949 -1;08868 -1;09077 -1;05617 -1;06551 -1;09668 -1;10249 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01254 P002.0680;04025 P002.0652;04309 P002.0653;05340 P002.0654;05949 P002.0655;05617 P002.0656;06551 P002.0657;08419 P002.0658;09003 P002.0659;06166 P002.0660;06616 P002.0661;08868 P002.0662;09077 P002.0663;09668 P002.0664;10249 P002.0665;10685 P002.0666;10918 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1972509) 67108864, degreeTerms% "01239 1;01245 -1;04927 -1;05390 -1;08315 -1;08467 -1;05340 -1;05949 -1;08868 -1;09077 -1;08275 -1;08762 -1;10400 -1;10721 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01245 P002.0680;04927 P002.0668;05340 P002.0654;05390 P002.0669;05949 P002.0655;08275 P002.0670;08419 P002.0658;08762 P002.0671;09003 P002.0659;08315 P002.0672;08868 P002.0662;08467 P002.0673;09077 P002.0663;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1709079) 67108864, degreeTerms% "01239 1;01242 -1;05144 -1;06138 -1;09536 -1;09709 -1;05617 -1;06551 -1;09668 -1;10249 -1;08275 -1;08762 -1;10400 -1;10721 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01242 P002.0680;05144 P002.0676;05617 P002.0656;06138 P002.0677;06551 P002.0657;08275 P002.0670;08419 P002.0658;08762 P002.0671;09003 P002.0659;09536 P002.0678;09668 P002.0664;09709 P002.0679;10249 P002.0665;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1881807) 67108864, degreeTerms% "05171 1;05177 -1;16298 -1;16959 -1;17049 -1;18542 -1;18145 -1;18877 -1;21978 -1;22599 -1;18242 -1;22211 -1;19088 -1;22794 -1;25691 -1;25914 -1;26052 -1;26833 -1;24146 -1;24212 -1;24741 -1;26428 -1;26497 -1;26607 -1;28129 -1;28250 -1;27435 -1;28308 -1;27748 -1;28427 -1;28527 -1;28648 -1;28769 -1;28913 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05177 R002.0854;16298 R002.0855;16959 R002.0856;17049 R002.0857;18542 R002.0858;18145 R002.0859;18877 R002.0860;21978 R002.0861;22599 R002.0862;18242 R002.0863;22211 R002.0864;19088 R002.0865;22794 R002.0866;25691 R002.0867;25914 R002.0868;26052 R002.0869;26833 R002.0870;24146 R002.0871;24212 R002.0872;24741 R002.0873;26428 R002.0874;26497 R002.0875;26607 R002.0876;28129 R002.0877;28250 R002.0878;27435 R002.0879;28308 R002.0880;27748 R002.0881;28427 R002.0882;28527 R002.0883;28648 R002.0884;28769 R002.0885;28913 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-922473) 16777216, degreeTerms% "05171 1;05176 -1;16415 -1;16959 -1;18386 -1;18542 -1;18431 -1;18877 -1;22522 -1;22599 -1;22068 -1;22211 -1;22696 -1;22794 -1;25856 -1;25914 -1;26767 -1;26833 -1;22145 -1;24212 -1;25738 -1;26428 -1;26070 -1;26607 -1;28184 -1;28250 -1;28277 -1;28308 -1;28361 -1;28427 -1;28582 -1;28648 -1;28835 -1;28913 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05176 R002.0854;16415 R002.0887;16959 R002.0856;18386 R002.0928;18542 R002.0858;18431 R002.0889;18877 R002.0860;22522 R002.0929;22599 R002.0862;22068 R002.0891;22211 R002.0864;22696 R002.0892;22794 R002.0866;25856 R002.0920;25914 R002.0868;26767 R002.0894;26833 R002.0870;22145 R002.0895;24212 R002.0872;25738 R002.0896;26428 R002.0874;26070 R002.0897;26607 R002.0876;28184 R002.0898;28250 R002.0878;28277 R002.0899;28308 R002.0880;28361 R002.0900;28427 R002.0882;28582 R002.0901;28648 R002.0884;28835 R002.0902;28913 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (104525) 16777216, degreeTerms% "05171 1;05175 -1;16701 -1;17049 -1;18386 -1;18542 -1;21843 -1;21978 -1;22522 -1;22599 -1;18953 -1;19088 -1;22696 -1;22794 -1;26012 -1;26052 -1;26767 -1;26833 -1;24488 -1;24741 -1;25738 -1;26428 -1;28095 -1;28129 -1;28184 -1;28250 -1;27482 -1;27748 -1;28361 -1;28427 -1;28703 -1;28769 -1;28835 -1;28913 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05175 R002.0854;16701 R002.0903;17049 R002.0857;18386 R002.0928;18542 R002.0858;21843 R002.0904;21978 R002.0861;22522 R002.0929;22599 R002.0862;18953 R002.0905;19088 R002.0865;22696 R002.0892;22794 R002.0866;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;24488 R002.0907;24741 R002.0873;25738 R002.0896;26428 R002.0874;28095 R002.0908;28129 R002.0877;28184 R002.0898;28250 R002.0878;27482 R002.0909;27748 R002.0881;28361 R002.0900;28427 R002.0882;28703 R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1074371) 67108864, degreeTerms% "05171 1;05174 -1;17939 -1;18145 -1;18431 -1;18877 -1;21843 -1;21978 -1;22522 -1;22599 -1;25639 -1;25691 -1;25856 -1;25914 -1;26012 -1;26052 -1;26767 -1;26833 -1;25958 -1;26497 -1;26070 -1;26607 -1;28095 -1;28129 -1;28184 -1;28250 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28769 -1;28835 -1;28913 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05174 R002.0854;17939 R002.0911;18145 R002.0859;18431 R002.0889;18877 R002.0860;21843 R002.0904;21978 R002.0861;22522 R002.0929;22599 R002.0862;25639 R002.0912;25691 R002.0867;25856 R002.0920;25914 R002.0868;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;25958 R002.0913;26497 R002.0875;26070 R002.0897;26607 R002.0876;28095 R002.0908;28129 R002.0877;28184 R002.0898;28250 R002.0878;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1047943) 67108864, degreeTerms% "05171 1;05173 -1;18016 -1;18242 -1;22068 -1;22211 -1;18953 -1;19088 -1;22696 -1;22794 -1;25639 -1;25691 -1;25856 -1;25914 -1;26012 -1;26052 -1;26767 -1;26833 -1;27403 -1;27435 -1;28277 -1;28308 -1;27482 -1;27748 -1;28361 -1;28427 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28769 -1;28835 -1;28913 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05173 R002.0854;18016 R002.0915;18242 R002.0863;22068 R002.0891;22211 R002.0864;18953 R002.0905;19088 R002.0865;22696 R002.0892;22794 R002.0866;25639 R002.0912;25691 R002.0867;25856 R002.0920;25914 R002.0868;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;27403 R002.0922;27435 R002.0879;28277 R002.0899;28308 R002.0880;27482 R002.0909;27748 R002.0881;28361 R002.0900;28427 R002.0882;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows05136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1030767) 16777216, degreeTerms% "05171 1;05172 -1;21785 -1;24146 -1;22145 -1;24212 -1;24488 -1;24741 -1;25738 -1;26428 -1;25958 -1;26497 -1;26070 -1;26607 -1;28095 -1;28129 -1;28184 -1;28250 -1;27403 -1;27435 -1;28277 -1;28308 -1;27482 -1;27748 -1;28361 -1;28427 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28769 -1;28835 -1;28913 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05172 R002.0854;21785 R002.0917;24146 R002.0871;22145 R002.0895;24212 R002.0872;24488 R002.0907;24741 R002.0873;25738 R002.0896;26428 R002.0874;25958 R002.0913;26497 R002.0875;26070 R002.0897;26607 R002.0876;28095 R002.0908;28129 R002.0877;28184 R002.0898;28250 R002.0878;27403 R002.0922;27435 R002.0879;28277 R002.0899;28308 R002.0880;27482 R002.0909;27748 R002.0881;28361 R002.0900;28427 R002.0882;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4061691) 67108864, degreeTerms% "01851 1;01853 -1;05184 -1;06226 -1;07153 -1;08674 -1;08548 -1;09103 -1;11950 -1;12032 -1;09572 -1;12553 -1;09944 -1;12708 -1;12808 -1;12968 -1;13117 -1;13327 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01853 P002.0921;05184 P002.0956;06226 P002.0926;07153 P002.0940;08674 P002.0927;08548 P002.0948;09103 P002.0928;11950 R002.0932;12032 P002.0929;09572 P002.0952;12553 P002.0954;09944 P002.0944;12708 P002.0935;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1056419) 16777216, degreeTerms% "01851 1;01861 -1;04500 -1;06226 -1;06084 -1;08674 -1;06224 -1;09103 -1;08672 -1;12032 -1;12294 -1;12553 -1;12396 -1;12708 -1;12551 -1;12968 -1;12704 -1;13327 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01861 P002.0921;04500 P002.0922;06084 P002.0923;06224 P002.0924;08672 P002.0925;06226 P002.0926;08674 P002.0927;09103 P002.0928;12032 P002.0929;12294 P002.0930;12396 P002.0931;12551 P002.0953;12704 P002.0933;12553 P002.0954;12708 P002.0935;12968 P002.0936;13327 P002.0937"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-355525) 16777216, degreeTerms% "01851 1;01857 -1;04773 -1;07153 -1;06084 -1;08674 -1;07150 -1;11950 -1;08672 -1;12032 -1;07260 -1;09944 -1;12396 -1;12708 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01857 P002.0921;04773 P002.0938;06084 P002.0923;07150 R002.0933;08672 P002.0925;07153 P002.0940;08674 P002.0927;11950 R002.0932;12032 P002.0929;07260 P002.0942;12396 P002.0931;09940 P002.0943;12704 P002.0933;09944 P002.0944;12708 P002.0935;13117 P002.0945;13327 P002.0937"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2377645) 67108864, degreeTerms% "01851 1;01854 -1;05181 -1;08548 -1;06224 -1;09103 -1;07150 -1;11950 -1;08672 -1;12032 -1;09568 -1;12808 -1;12551 -1;12968 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01854 P002.0921;05181 P002.0947;06224 P002.0924;07150 R002.0933;08672 P002.0925;08548 P002.0948;09103 P002.0928;11950 R002.0932;12032 P002.0929;09568 P002.0949;12551 P002.0953;09940 P002.0943;12704 P002.0933;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-16533) 16777216, degreeTerms% "01851 1;01852 -1;05990 -1;09572 -1;12294 -1;12553 -1;07260 -1;09944 -1;12396 -1;12708 -1;09568 -1;12808 -1;12551 -1;12968 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01852 P002.0921;05990 P002.0951;12294 P002.0930;07260 P002.0942;12396 P002.0931;09568 P002.0949;12551 P002.0953;09940 P002.0943;12704 P002.0933;09572 P002.0952;12553 P002.0954;09944 P002.0944;12708 P002.0935;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4967325) 67108864, degreeTerms% "05178 1;05184 -1;16299 -1;16961 -1;17051 -1;18544 -1;18146 -1;18879 -1;21979 -1;22601 -1;18244 -1;22214 -1;19091 -1;22798 -1;25693 -1;25915 -1;26056 -1;26834 -1;24147 -1;24214 -1;24744 -1;26430 -1;26498 -1;26608 -1;28130 -1;28251 -1;27439 -1;28309 -1;27752 -1;28428 -1;28528 -1;28649 -1;28770 -1;28914 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05184 R002.0854;16299 R002.0855;16961 R002.0856;17051 R002.0857;18544 R002.0858;18146 R002.0859;18879 R002.0860;21979 R002.0861;22601 R002.0862;18244 R002.0863;22214 R002.0864;19091 R002.0865;22798 R002.0866;25693 R002.0867;25915 R002.0868;26056 R002.0869;26834 R002.0870;24147 R002.0871;24214 R002.0872;24744 R002.0873;26430 R002.0874;26498 R002.0875;26608 R002.0876;28130 R002.0877;28251 R002.0878;27439 R002.0879;28309 R002.0934;27752 R002.0881;28428 R002.0882;28528 R002.0883;28649 R002.0884;28770 R002.0885;28914 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4067637) 67108864, degreeTerms% "05178 1;05183 -1;16416 -1;16961 -1;18388 -1;18544 -1;18433 -1;18879 -1;22524 -1;22601 -1;22070 -1;22214 -1;22700 -1;22798 -1;25857 -1;25915 -1;26768 -1;26834 -1;22147 -1;24214 -1;25740 -1;26430 -1;26071 -1;26608 -1;28185 -1;28251 -1;28278 -1;28309 -1;28362 -1;28428 -1;28583 -1;28649 -1;28836 -1;28914 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05183 R002.0854;16416 R002.0887;16961 R002.0856;18388 R002.0928;18544 R002.0858;18433 R002.0889;18879 R002.0860;22524 R002.0929;22601 R002.0862;22070 R002.0891;22214 R002.0864;22700 R002.0892;22798 R002.0866;25857 R002.0920;25915 R002.0868;26768 R002.0894;26834 R002.0870;22147 R002.0895;24214 R002.0872;25740 R002.0896;26430 R002.0874;26071 R002.0897;26608 R002.0876;28185 R002.0898;28251 R002.0878;28278 R002.0935;28309 R002.0934;28362 R002.0900;28428 R002.0882;28583 R002.0901;28649 R002.0884;28836 R002.0902;28914 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (271503) 67108864, degreeTerms% "05178 1;05182 -1;16706 -1;17051 -1;18388 -1;18544 -1;21844 -1;21979 -1;22524 -1;22601 -1;18956 -1;19091 -1;22700 -1;22798 -1;26016 -1;26056 -1;26768 -1;26834 -1;24494 -1;24744 -1;25740 -1;26430 -1;28096 -1;28130 -1;28185 -1;28251 -1;27487 -1;27752 -1;28362 -1;28428 -1;28704 -1;28770 -1;28836 -1;28914 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05182 R002.0854;16706 R002.0903;17051 R002.0857;18388 R002.0928;18544 R002.0858;21844 R002.0904;21979 R002.0861;22524 R002.0929;22601 R002.0862;18956 R002.0905;19091 R002.0865;22700 R002.0892;22798 R002.0866;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;24494 R002.0907;24744 R002.0873;25740 R002.0896;26430 R002.0874;28096 R002.0908;28130 R002.0877;28185 R002.0898;28251 R002.0878;27487 R002.0909;27752 R002.0881;28362 R002.0900;28428 R002.0882;28704 R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2415763) 67108864, degreeTerms% "05178 1;05181 -1;17940 -1;18146 -1;18433 -1;18879 -1;21844 -1;21979 -1;22524 -1;22601 -1;25636 -1;25693 -1;25857 -1;25915 -1;26016 -1;26056 -1;26768 -1;26834 -1;25959 -1;26498 -1;26071 -1;26608 -1;28096 -1;28130 -1;28185 -1;28251 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;28914 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05181 R002.0854;17940 R002.0911;18146 R002.0859;18433 R002.0889;18879 R002.0860;21844 R002.0904;21979 R002.0861;22524 R002.0929;22601 R002.0862;25636 R002.0927;25693 R002.0867;25857 R002.0920;25915 R002.0868;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;25959 R002.0913;26498 R002.0875;26071 R002.0897;26608 R002.0876;28096 R002.0908;28130 R002.0877;28185 R002.0898;28251 R002.0878;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (302043) 33554432, degreeTerms% "05178 1;05180 -1;18011 -1;18244 -1;22070 -1;22214 -1;18956 -1;19091 -1;22700 -1;22798 -1;25636 -1;25693 -1;25857 -1;25915 -1;26016 -1;26056 -1;26768 -1;26834 -1;27408 -1;27439 -1;28278 -1;28309 -1;27487 -1;27752 -1;28362 -1;28428 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;28914 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05180 R002.0854;18011 R002.0915;18244 R002.0863;22070 R002.0891;22214 R002.0864;18956 R002.0905;19091 R002.0865;22700 R002.0892;22798 R002.0866;25636 R002.0927;25693 R002.0867;25857 R002.0920;25915 R002.0868;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;27408 R002.0922;27439 R002.0879;28278 R002.0935;28309 R002.0934;27487 R002.0909;27752 R002.0881;28362 R002.0900;28428 R002.0882;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (551475) 33554432, degreeTerms% "05178 1;05179 -1;21786 -1;24147 -1;22147 -1;24214 -1;24494 -1;24744 -1;25740 -1;26430 -1;25959 -1;26498 -1;26071 -1;26608 -1;28096 -1;28130 -1;28185 -1;28251 -1;27408 -1;27439 -1;28278 -1;28309 -1;27487 -1;27752 -1;28362 -1;28428 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;28914 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05179 R002.0854;21786 R002.0917;24147 R002.0871;22147 R002.0895;24214 R002.0872;24494 R002.0907;24744 R002.0873;25740 R002.0896;26430 R002.0874;25959 R002.0913;26498 R002.0875;26071 R002.0897;26608 R002.0876;28096 R002.0908;28130 R002.0877;28185 R002.0898;28251 R002.0878;27408 R002.0922;27439 R002.0879;28278 R002.0935;28309 R002.0934;27487 R002.0909;27752 R002.0881;28362 R002.0900;28428 R002.0882;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-403575) 33554432, degreeTerms% "00333 1;00336 -1;01194 -1;02653 -1;01568 -1;02950 -1;02072 -1;03130 -1;02312 -1;03376 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00336 P001.0481;01194 P001.0535;01568 P001.0525;02072 P001.0532;02312 P002.0685;02653 P001.0536;02950 P001.0529;03130 P001.0534;03376 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-172691) 67108864, degreeTerms% "00333 1;00334 -1;01881 -1;02653 -1;02441 -1;02950 -1;02569 -1;03130 -1;02823 -1;03376 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00334 P001.0481;01881 P001.0537;02441 P001.0527;02569 P001.0573;02823 P001.0528;02653 P001.0536;02950 P001.0529;03130 P001.0534;03376 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-57155) 2097152, degreeTerms% "00333 1;00352 -1;00912 -1;01568 -1;02441 -1;02950 -1;01487 -1;02312 -1;02823 -1;03376 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00352 P001.0481;00912 P001.0523;01487 P002.0684;01568 P001.0525;02312 P002.0685;02441 P001.0527;02823 P001.0528;02950 P001.0529;03376 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3888245) 67108864, degreeTerms% "00333 1;00342 -1;01148 -1;02072 -1;02569 -1;03130 -1;01487 -1;02312 -1;02823 -1;03376 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00342 P001.0481;01148 P001.0572;01487 P002.0684;02072 P001.0532;02312 P002.0685;02569 P001.0573;02823 P001.0528;03130 P001.0534;03376 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-630437) 33554432, degreeTerms% "01867 1;01869 -1;05191 -1;06254 -1;07140 -1;08695 -1;08560 -1;09115 -1;11955 -1;12044 -1;09546 -1;12554 -1;09916 -1;12683 -1;12761 -1;12974 -1;13070 -1;13333 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01869 P002.0921;05191 P002.0956;06254 P002.0926;07140 P002.0940;08695 P002.0927;08560 P002.0948;09115 P002.0928;11955 R002.0932;12044 P002.0929;09546 P002.0952;12554 P002.0934;09916 P002.0944;12683 P002.0935;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-509877) 67108864, degreeTerms% "01867 1;01881 -1;04505 -1;06254 -1;06090 -1;08695 -1;06231 -1;09115 -1;08679 -1;12044 -1;12293 -1;12554 -1;12342 -1;12683 -1;12522 -1;12974 -1;12601 -1;13333 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01881 P002.0921;04505 P002.0922;06090 P002.0923;06231 P002.0924;08679 P002.0925;06254 P002.0926;08695 P002.0927;09115 P002.0928;12044 P002.0929;12293 P002.0955;12342 P002.0931;12522 P002.0932;12601 P002.0933;12554 P002.0934;12683 P002.0935;12974 P002.0936;13333 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (697767) 33554432, degreeTerms% "01867 1;01876 -1;04760 -1;07140 -1;06090 -1;08695 -1;07104 -1;11955 -1;08679 -1;12044 -1;07229 -1;09916 -1;12342 -1;12683 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01876 P002.0921;04760 P002.0938;06090 P002.0923;07104 R002.0933;08679 P002.0925;07140 P002.0940;08695 P002.0927;11955 R002.0932;12044 P002.0929;07229 P002.0942;12342 P002.0931;09814 P002.0943;12601 P002.0933;09916 P002.0944;12683 P002.0935;13070 P002.0945;13333 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1384291) 33554432, degreeTerms% "01867 1;01872 -1;05090 -1;08560 -1;06231 -1;09115 -1;07104 -1;11955 -1;08679 -1;12044 -1;09514 -1;12761 -1;12522 -1;12974 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01872 P002.0921;05090 P002.0947;06231 P002.0924;07104 R002.0933;08679 P002.0925;08560 P002.0948;09115 P002.0928;11955 R002.0932;12044 P002.0929;09514 P002.0949;12522 P002.0932;09814 P002.0943;12601 P002.0933;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-489285) 67108864, degreeTerms% "01867 1;01868 -1;06040 -1;09546 -1;12293 -1;12554 -1;07229 -1;09916 -1;12342 -1;12683 -1;09514 -1;12761 -1;12522 -1;12974 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01868 P002.0921;06040 P002.0951;12293 P002.0955;07229 P002.0942;12342 P002.0931;09514 P002.0949;12522 P002.0932;09814 P002.0943;12601 P002.0933;09546 P002.0952;12554 P002.0934;09916 P002.0944;12683 P002.0935;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-676453) 67108864, degreeTerms% "01184 1;01194 -1;04058 -1;05655 -1;04286 -1;06623 -1;05376 -1;08447 -1;05919 -1;09057 -1;06113 -1;09716 -1;06516 -1;10255 -1;08720 -1;10714 -1;08977 -1;10899 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01194 P002.0680;04058 P002.0681;04286 P002.0653;05376 P002.0669;05919 P002.0655;06113 P002.0677;06516 P002.0657;08720 P002.0671;08977 P002.0659;05655 P002.0682;06623 P002.0661;08447 P002.0673;09057 P002.0663;09716 P002.0679;10255 P002.0687;10714 P002.0675;10899 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1381973) 67108864, degreeTerms% "01184 1;01185 -1;05190 -1;05655 -1;06179 -1;06623 -1;08303 -1;08447 -1;08847 -1;09057 -1;09543 -1;09716 -1;09674 -1;10255 -1;10381 -1;10714 -1;10664 -1;10899 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01185 P002.0680;05190 P002.0683;06179 P002.0660;05655 P002.0682;06623 P002.0661;08303 P002.0672;08847 P002.0662;08447 P002.0673;09057 P002.0663;09543 P002.0678;09674 P002.0686;09716 P002.0679;10255 P002.0687;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-10647) 4194304, degreeTerms% "01184 1;01199 -1;04006 -1;04286 -1;06179 -1;06623 -1;05277 -1;05919 -1;08847 -1;09057 -1;05589 -1;06516 -1;09674 -1;10255 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01199 P002.0680;04006 P002.0652;04286 P002.0653;05277 P002.0654;05919 P002.0655;05589 P002.0656;06516 P002.0657;08399 P002.0658;08977 P002.0659;06179 P002.0660;06623 P002.0661;08847 P002.0662;09057 P002.0663;09674 P002.0686;10255 P002.0687;10664 P002.0666;10899 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1361441) 33554432, degreeTerms% "01184 1;01190 -1;04915 -1;05376 -1;08303 -1;08447 -1;05277 -1;05919 -1;08847 -1;09057 -1;08240 -1;08720 -1;10381 -1;10714 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01190 P002.0680;04915 P002.0688;05277 P002.0654;05376 P002.0669;05919 P002.0655;08240 P002.0689;08399 P002.0658;08720 P002.0671;08977 P002.0659;08303 P002.0672;08847 P002.0662;08447 P002.0673;09057 P002.0663;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (587473) 33554432, degreeTerms% "01184 1;01187 -1;05116 -1;06113 -1;09543 -1;09716 -1;05589 -1;06516 -1;09674 -1;10255 -1;08240 -1;08720 -1;10381 -1;10714 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01187 P002.0680;05116 P002.0676;05589 P002.0656;06113 P002.0677;06516 P002.0657;08240 P002.0689;08399 P002.0658;08720 P002.0671;08977 P002.0659;09543 P002.0678;09674 P002.0686;09716 P002.0679;10255 P002.0687;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1808235) 67108864, degreeTerms% "05185 1;05191 -1;16300 -1;16962 -1;17050 -1;18546 -1;18147 -1;18880 -1;21980 -1;22603 -1;18243 -1;22212 -1;19089 -1;22795 -1;25687 -1;25916 -1;26053 -1;26835 -1;24151 -1;24219 -1;24743 -1;26436 -1;26505 -1;26615 -1;28131 -1;28252 -1;27436 -1;28309 -1;27749 -1;28429 -1;28529 -1;28650 -1;28771 -1;28915 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05191 R002.0854;16300 R002.0855;16962 R002.0856;17050 R002.0857;18546 R002.0858;18147 R002.0859;18880 R002.0860;21980 R002.0861;22603 R002.0862;18243 R002.0863;22212 R002.0864;19089 R002.0865;22795 R002.0866;25687 R002.0867;25916 R002.0868;26053 R002.0869;26835 R002.0870;24151 R002.0871;24219 R002.0872;24743 R002.0873;26436 R002.0874;26505 R002.0875;26615 R002.0876;28131 R002.0877;28252 R002.0878;27436 R002.0879;28309 R002.0880;27749 R002.0881;28429 R002.0882;28529 R002.0883;28650 R002.0884;28771 R002.0885;28915 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (131383) 67108864, degreeTerms% "05185 1;05190 -1;16420 -1;16962 -1;18392 -1;18546 -1;18437 -1;18880 -1;22528 -1;22603 -1;22069 -1;22212 -1;22698 -1;22795 -1;25860 -1;25916 -1;26769 -1;26835 -1;22152 -1;24219 -1;25745 -1;26436 -1;26076 -1;26615 -1;28186 -1;28252 -1;28278 -1;28309 -1;28363 -1;28429 -1;28584 -1;28650 -1;28837 -1;28915 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05190 R002.0854;16420 R002.0887;16962 R002.0856;18392 R002.0928;18546 R002.0858;18437 R002.0889;18880 R002.0860;22528 R002.0929;22603 R002.0862;22069 R002.0891;22212 R002.0864;22698 R002.0892;22795 R002.0866;25860 R002.0920;25916 R002.0868;26769 R002.0894;26835 R002.0870;22152 R002.0895;24219 R002.0872;25745 R002.0896;26436 R002.0874;26076 R002.0897;26615 R002.0876;28186 R002.0898;28252 R002.0878;28278 R002.0899;28309 R002.0880;28363 R002.0900;28429 R002.0882;28584 R002.0901;28650 R002.0884;28837 R002.0902;28915 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (670411) 67108864, degreeTerms% "05185 1;05189 -1;16702 -1;17050 -1;18392 -1;18546 -1;21845 -1;21980 -1;22528 -1;22603 -1;18955 -1;19089 -1;22698 -1;22795 -1;26013 -1;26053 -1;26769 -1;26835 -1;24490 -1;24743 -1;25745 -1;26436 -1;28097 -1;28131 -1;28186 -1;28252 -1;27483 -1;27749 -1;28363 -1;28429 -1;28705 -1;28771 -1;28837 -1;28915 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05189 R002.0854;16702 R002.0903;17050 R002.0857;18392 R002.0928;18546 R002.0858;21845 R002.0904;21980 R002.0861;22528 R002.0929;22603 R002.0862;18955 R002.0905;19089 R002.0865;22698 R002.0892;22795 R002.0866;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;24490 R002.0907;24743 R002.0873;25745 R002.0896;26436 R002.0874;28097 R002.0908;28131 R002.0877;28186 R002.0898;28252 R002.0878;27483 R002.0909;27749 R002.0881;28363 R002.0900;28429 R002.0882;28705 R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (321367) 33554432, degreeTerms% "05185 1;05188 -1;17933 -1;18147 -1;18437 -1;18880 -1;21845 -1;21980 -1;22528 -1;22603 -1;25638 -1;25687 -1;25860 -1;25916 -1;26013 -1;26053 -1;26769 -1;26835 -1;25962 -1;26505 -1;26076 -1;26615 -1;28097 -1;28131 -1;28186 -1;28252 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;28771 -1;28837 -1;28915 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05188 R002.0854;17933 R002.0930;18147 R002.0859;18437 R002.0889;18880 R002.0860;21845 R002.0904;21980 R002.0861;22528 R002.0929;22603 R002.0862;25638 R002.0912;25687 R002.0867;25860 R002.0920;25916 R002.0868;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;25962 R002.0931;26505 R002.0875;26076 R002.0897;26615 R002.0876;28097 R002.0908;28131 R002.0877;28186 R002.0898;28252 R002.0878;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (640535) 33554432, degreeTerms% "05185 1;05187 -1;18017 -1;18243 -1;22069 -1;22212 -1;18955 -1;19089 -1;22698 -1;22795 -1;25638 -1;25687 -1;25860 -1;25916 -1;26013 -1;26053 -1;26769 -1;26835 -1;27404 -1;27436 -1;28278 -1;28309 -1;27483 -1;27749 -1;28363 -1;28429 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;28771 -1;28837 -1;28915 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05187 R002.0854;18017 R002.0915;18243 R002.0863;22069 R002.0891;22212 R002.0864;18955 R002.0905;19089 R002.0865;22698 R002.0892;22795 R002.0866;25638 R002.0912;25687 R002.0867;25860 R002.0920;25916 R002.0868;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;27404 R002.0922;27436 R002.0879;28278 R002.0899;28309 R002.0880;27483 R002.0909;27749 R002.0881;28363 R002.0900;28429 R002.0882;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3515175) 67108864, degreeTerms% "05185 1;05186 -1;21791 -1;24151 -1;22152 -1;24219 -1;24490 -1;24743 -1;25745 -1;26436 -1;25962 -1;26505 -1;26076 -1;26615 -1;28097 -1;28131 -1;28186 -1;28252 -1;27404 -1;27436 -1;28278 -1;28309 -1;27483 -1;27749 -1;28363 -1;28429 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;28771 -1;28837 -1;28915 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05186 R002.0854;21791 R002.0917;24151 R002.0871;22152 R002.0895;24219 R002.0872;24490 R002.0907;24743 R002.0873;25745 R002.0896;26436 R002.0874;25962 R002.0931;26505 R002.0875;26076 R002.0897;26615 R002.0876;28097 R002.0908;28131 R002.0877;28186 R002.0898;28252 R002.0878;27404 R002.0922;27436 R002.0879;28278 R002.0899;28309 R002.0880;27483 R002.0909;27749 R002.0881;28363 R002.0900;28429 R002.0882;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05168
end
