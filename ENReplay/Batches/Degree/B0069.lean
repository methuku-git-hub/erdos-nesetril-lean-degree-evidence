module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-89367) 33554432, degreeTerms% "04904 1;04908 -1;16230 -1;16875 -1;16880 -1;18374 -1;18083 -1;18842 -1;21858 -1;22500 -1;18091 -1;21867 -2;18846 -1;22505 -2;25647 -1;25793 -2;25802 -1;26466 -2;21771 -1;21888 -1;25738 -1;26428 -1;25777 -1;26455 -1;25832 -1;26493 -1;27323 -1;27361 -1;27365 -1;27388 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04908 R001.0625;16230 R001.0626;16875 R001.0627;16880 R001.0628;18374 R001.0629;18083 R001.0630;18842 R001.0631;21858 R001.0632;22500 R001.0633;18091 R001.0634;21867 R001.0635;18846 R001.0636;22505 R001.0637;25647 R001.0638;25793 R001.0639;25802 R002.0640;26466 R002.0641;21771 R002.0642;21867 R002.0643;21888 R002.0644;22505 R002.0645;25738 R002.0646;25793 R002.0647;26428 R002.0648;26466 R002.0649;25777 R002.0650;26455 R002.0651;25832 R002.0652;26493 R002.0653;27323 R002.0654;27361 R002.0655;27365 R002.0656;27388 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-89367) 33554432, degreeTerms% "04904 1;04908 -1;16230 -1;16875 -1;16880 -1;18374 -1;18083 -1;18842 -1;21858 -1;22500 -1;21771 -1;21867 -2;21888 -1;22505 -2;25738 -1;25793 -2;26428 -1;26466 -2;18091 -1;18846 -1;25647 -1;25802 -1;25777 -1;26455 -1;25832 -1;26493 -1;27323 -1;27361 -1;27365 -1;27388 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04908 R001.0625;16230 R001.0626;16875 R001.0627;16880 R001.0628;18374 R001.0629;18083 R001.0630;18842 R001.0631;21858 R001.0632;22500 R001.0633;18091 R001.0634;21867 R001.0635;18846 R001.0636;22505 R001.0637;25647 R001.0638;25793 R001.0639;25802 R002.0640;26466 R002.0641;21771 R002.0642;21867 R002.0643;21888 R002.0644;22505 R002.0645;25738 R002.0646;25793 R002.0647;26428 R002.0648;26466 R002.0649;25777 R002.0650;26455 R002.0651;25832 R002.0652;26493 R002.0653;27323 R002.0654;27361 R002.0655;27365 R002.0656;27388 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-45685) 33554432, degreeTerms% "04904 1;04907 -1;16240 -1;16880 -2;18374 -1;21766 -1;21858 -2;22500 -1;18109 -2;18846 -2;21888 -2;22505 -2;25747 -2;25802 -2;26428 -2;26466 -2;25664 -1;25832 -2;26493 -1;27332 -1;27365 -2;27388 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04907 R002.0658;16240 R002.0659;16880 R001.0628;16880 R002.0660;18374 R001.0629;21766 R002.0661;21858 R001.0632;21858 R002.0662;22500 R001.0633;18109 R002.0663;18846 R001.0636;21888 R002.0664;22505 R001.0637;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;18109 R002.0667;21888 R002.0644;18846 R002.0668;22505 R002.0645;25747 R002.0669;26428 R002.0648;25802 R002.0670;26466 R002.0649;25664 R002.0671;25832 R002.0652;25832 R002.0672;26493 R002.0653;27332 R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (229503) 16777216, degreeTerms% "04904 1;04906 -1;17924 -1;18083 -2;18842 -1;21766 -1;21858 -2;22500 -1;25620 -2;25647 -2;25738 -2;25793 -2;25747 -2;25802 -2;26428 -2;26466 -2;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;27388 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04906 R002.0658;17924 R002.0675;18083 R001.0630;18083 R002.0676;18842 R001.0631;21766 R002.0661;21858 R001.0632;21858 R002.0662;22500 R001.0633;25620 R002.0677;25647 R001.0638;25738 R002.0678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25620 R002.0679;25738 R002.0646;25647 R002.0680;25793 R002.0647;25747 R002.0669;26428 R002.0648;25802 R002.0670;26466 R002.0649;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (246153) 33554432, degreeTerms% "04904 1;04905 -1;17929 -1;18091 -1;21771 -1;21867 -1;18109 -1;18846 -1;21888 -1;22505 -1;25620 -1;25647 -1;25738 -1;25793 -1;25747 -1;25802 -1;26428 -1;26466 -1;25637 -1;25777 -2;26455 -1;25664 -1;25832 -2;26493 -1;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;27388 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04905 R001.0625;17929 R002.0683;18091 R001.0634;21771 R002.0684;21867 R001.0635;18109 R002.0663;18846 R001.0636;21888 R002.0664;22505 R001.0637;25620 R002.0677;25647 R001.0638;25738 R002.0678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25637 R002.0685;25777 R002.0650;25777 R002.0686;26455 R002.0651;25664 R002.0671;25832 R002.0652;25832 R002.0672;26493 R002.0653;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (246153) 33554432, degreeTerms% "04904 1;04905 -1;17929 -1;21771 -1;18091 -1;21867 -1;18109 -1;21888 -1;18846 -1;22505 -1;25620 -1;25738 -1;25647 -1;25793 -1;25747 -1;26428 -1;25802 -1;26466 -1;25637 -1;25777 -2;26455 -1;25664 -1;25832 -2;26493 -1;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;27388 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04905 R001.0625;17929 R002.0683;18091 R001.0634;21771 R002.0684;21867 R001.0635;18109 R002.0663;18846 R001.0636;21888 R002.0664;22505 R001.0637;25620 R002.0677;25647 R001.0638;25738 R002.0678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25637 R002.0685;25777 R002.0650;25777 R002.0686;26455 R002.0651;25664 R002.0671;25832 R002.0652;25832 R002.0672;26493 R002.0653;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00104 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3913337) 67108864, degreeTerms% "00104 1;00109 -1;00323 -1;00568 -2;00712 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00109 P001.0443;00323 P001.0481;00568 P001.0478;00568 P001.0482;00712 P001.0480"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00104 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (331385) 33554432, degreeTerms% "00104 1;00105 -1;00391 -1;00568 -1;00656 -1;00712 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00105 P001.0569;00391 P001.0477;00568 P001.0478;00656 P001.0479;00712 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (331385) 33554432, degreeTerms% "00104 1;00105 -1;00391 -1;00568 -1;00656 -1;00712 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1463797) 67108864, degreeTerms% "00376 1;00381 -1;01138 -1;02099 -1;01512 -1;02337 -1;02602 -1;03205 -1;02893 -1;03451 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00381 P001.0481;01138 P001.0531;01512 P001.0524;02099 P001.0532;02337 P001.0526;02602 P001.0533;02893 P001.0528;03205 P001.0534;03451 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1578877) 33554432, degreeTerms% "00376 1;00378 -1;01214 -1;02099 -1;01591 -1;02337 -1;02746 -1;03205 -1;03008 -1;03451 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00378 P001.0481;01214 P001.0535;01591 P001.0525;02099 P001.0532;02337 P001.0526;02746 P001.0536;03008 P001.0529;03205 P001.0534;03451 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1147429) 33554432, degreeTerms% "00376 1;00391 -1;00934 -1;01512 -1;01591 -1;02337 -1;02469 -1;02893 -1;03008 -1;03451 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00391 P001.0481;00934 P001.0523;01512 P001.0524;01591 P001.0525;02337 P001.0526;02469 P001.0527;02893 P001.0528;03008 P001.0529;03451 P001.0530"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2408851) 67108864, degreeTerms% "00376 1;00377 -1;01999 -1;02602 -1;02746 -1;03205 -1;02469 -1;02893 -1;03008 -1;03451 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00377 P001.0481;01999 P001.0537;02469 P001.0527;02602 P001.0533;02893 P001.0528;02746 P001.0536;03008 P001.0529;03205 P001.0534;03451 P001.0530"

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

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2796823) 67108864, degreeTerms% "01208 1;01210 -1;04913 -1;05287 -2;05928 -1;08251 -2;08407 -2;08736 -2;08991 -2;10389 -1;10673 -2;10907 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01210 P002.0651;04913 P002.0690;05287 P002.0654;05287 P002.0669;05928 P002.0655;08251 P002.0689;08407 P002.0658;08736 P002.0671;08991 P002.0659;08251 P002.0691;08736 P002.0662;08407 P002.0673;08991 P002.0663;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (997501) 67108864, degreeTerms% "01208 1;01214 -1;04014 -1;05287 -1;04295 -1;05928 -1;05604 -1;08407 -1;06538 -2;08991 -2;06127 -1;08736 -1;09701 -1;10673 -1;10273 -1;10907 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01214 P002.0651;04014 P002.0652;04295 P002.0653;05287 P002.0654;05928 P002.0655;05604 P002.0656;06538 P002.0657;08407 P002.0658;08991 P002.0659;06127 P002.0660;06538 P002.0661;08736 P002.0662;08991 P002.0663;09701 P002.0686;10273 P002.0687;10673 P002.0666;10907 P002.0667"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (997501) 67108864, degreeTerms% "01208 1;01214 -1;04014 -1;05287 -1;04295 -1;05928 -1;06127 -1;08736 -1;06538 -2;08991 -2;05604 -1;08407 -1;09701 -1;10673 -1;10273 -1;10907 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01214 P002.0651;04014 P002.0652;04295 P002.0653;05287 P002.0654;05928 P002.0655;05604 P002.0656;06538 P002.0657;08407 P002.0658;08991 P002.0659;06127 P002.0660;06538 P002.0661;08736 P002.0662;08991 P002.0663;09701 P002.0686;10273 P002.0687;10673 P002.0666;10907 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (252247) 67108864, degreeTerms% "01208 1;01209 -1;05139 -1;08251 -1;05604 -1;08407 -1;06127 -1;08736 -1;06538 -1;08991 -1;09582 -1;10389 -1;09701 -2;10673 -2;10273 -1;10907 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01209 P002.0651;05139 P002.0676;05604 P002.0656;06127 P002.0677;06538 P002.0657;08251 P002.0689;08407 P002.0658;08736 P002.0671;08991 P002.0659;09582 P002.0678;09701 P002.0686;09701 P002.0692;10273 P002.0687;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (252247) 67108864, degreeTerms% "01208 1;01209 -1;05139 -1;08251 -1;06127 -1;08736 -1;05604 -1;08407 -1;06538 -1;08991 -1;09582 -1;10389 -1;09701 -2;10673 -2;10273 -1;10907 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01209 P002.0651;05139 P002.0676;05604 P002.0656;06127 P002.0677;06538 P002.0657;08251 P002.0689;08407 P002.0658;08736 P002.0671;08991 P002.0659;09582 P002.0678;09701 P002.0686;09701 P002.0692;10273 P002.0687;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-759121) 33554432, degreeTerms% "00314 1;00323 -1;00899 -1;01475 -2;02302 -1;02456 -1;02851 -2;03362 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00323 P001.0481;00899 P001.0523;01475 P001.0524;01475 P001.0525;02302 P001.0526;02456 P001.0527;02851 P001.0528;02851 P001.0570;03362 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (10219) 262144, degreeTerms% "00314 1;00316 -1;01133 -1;01475 -1;02059 -1;02302 -1;02597 -1;02851 -1;03116 -1;03362 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00316 P001.0571;01133 P001.0572;01475 P001.0524;02059 P001.0532;02302 P001.0526;02597 P001.0573;02851 P001.0528;03116 P001.0534;03362 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (10219) 262144, degreeTerms% "00314 1;00316 -1;01133 -1;01475 -1;02059 -1;02302 -1;02597 -1;02851 -1;03116 -1;03362 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6351721) 33554432, degreeTerms% "00314 1;00315 -1;01981 -1;02456 -1;02597 -2;02851 -2;03116 -1;03362 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00315 P001.0481;01981 P001.0537;02456 P001.0527;02597 P001.0573;02851 P001.0528;02597 P001.0536;02851 P001.0570;03116 P001.0534;03362 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-688859) 67108864, degreeTerms% "01126 1;01138 -1;03976 -1;05224 -1;04263 -1;05892 -1;05506 -1;08353 -1;06419 -1;08924 -1;06096 -1;08687 -1;06447 -1;08945 -1;09632 -1;10631 -1;10234 -1;10880 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01138 P002.0680;03976 P002.0652;04263 P002.0653;05224 P002.0654;05892 P002.0655;05506 P002.0656;06419 P002.0657;08353 P002.0658;08924 P002.0659;06096 P002.0660;06447 P002.0661;08687 P002.0662;08945 P002.0663;09632 P002.0664;10234 P002.0665;10631 P002.0666;10880 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-408479) 8388608, degreeTerms% "01126 1;01129 -1;04912 -1;05224 -1;05245 -1;05892 -1;08237 -1;08353 -1;08666 -1;08924 -1;08249 -1;08687 -1;08367 -1;08945 -1;10362 -1;10631 -1;10645 -1;10880 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01129 P002.0680;04912 P002.0668;05224 P002.0654;05245 P002.0669;05892 P002.0655;08237 P002.0670;08353 P002.0658;08666 P002.0671;08924 P002.0659;08249 P002.0672;08687 P002.0662;08367 P002.0673;08945 P002.0663;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-62923) 2097152, degreeTerms% "01126 1;01133 -1;03989 -1;04263 -1;05245 -1;05892 -1;06077 -1;06419 -1;08666 -1;08924 -1;05527 -1;06447 -1;08367 -1;08945 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01133 P002.0680;03989 P002.0681;04263 P002.0653;05245 P002.0669;05892 P002.0655;06077 P002.0677;06419 P002.0657;08666 P002.0671;08924 P002.0659;05527 P002.0682;06447 P002.0661;08367 P002.0673;08945 P002.0663;09646 P002.0679;10234 P002.0665;10645 P002.0675;10880 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-234131) 4194304, degreeTerms% "01126 1;01128 -1;05076 -1;05506 -1;08237 -1;08353 -1;06077 -1;06419 -1;08666 -1;08924 -1;09521 -1;09632 -1;10362 -1;10631 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01128 P002.0680;05076 P002.0676;05506 P002.0656;06077 P002.0677;06419 P002.0657;08237 P002.0670;08353 P002.0658;08666 P002.0671;08924 P002.0659;09521 P002.0678;09632 P002.0664;09646 P002.0679;10234 P002.0665;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2019157) 67108864, degreeTerms% "01126 1;01127 -1;05104 -1;06096 -1;08249 -1;08687 -1;05527 -1;06447 -1;08367 -1;08945 -1;09521 -1;09632 -1;10362 -1;10631 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01127 P002.0680;05104 P002.0683;06096 P002.0660;05527 P002.0682;06447 P002.0661;08249 P002.0672;08687 P002.0662;08367 P002.0673;08945 P002.0663;09521 P002.0678;09632 P002.0664;09646 P002.0679;10234 P002.0665;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (408691) 67108864, degreeTerms% "04909 1;04913 -1;16231 -1;16876 -2;18375 -1;18084 -2;18843 -2;21859 -2;22501 -2;25648 -1;25794 -2;26467 -1;21773 -1;21870 -2;22508 -1;25744 -2;25799 -2;26435 -2;26473 -2;27324 -1;27362 -2;27389 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04913 R002.0687;16231 R001.0626;16876 R001.0627;16876 R001.0628;18375 R001.0629;18084 R001.0630;18843 R001.0631;21859 R001.0632;22501 R001.0633;18084 R001.0634;21859 R001.0635;18843 R001.0636;22501 R001.0637;25648 R001.0638;25794 R001.0639;25794 R002.0640;26467 R002.0641;21773 R002.0642;21870 R002.0643;21870 R002.0644;22508 R002.0645;25744 R002.0646;25799 R002.0647;26435 R002.0648;26473 R002.0649;25744 R002.0650;26435 R002.0651;25799 R002.0652;26473 R002.0653;27324 R002.0654;27362 R002.0655;27362 R002.0656;27389 R002.0657"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (12961) 67108864, degreeTerms% "04909 1;04912 -1;16233 -1;16876 -1;16883 -1;18375 -1;18087 -1;18843 -1;21862 -2;22501 -2;21767 -1;21859 -1;25739 -1;25794 -1;26429 -1;26467 -1;18094 -1;21870 -1;18849 -1;22508 -1;25652 -1;25799 -1;25807 -2;26473 -2;25752 -1;26435 -1;27326 -1;27362 -1;27367 -1;27389 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04912 R002.0687;16233 R002.0688;16876 R001.0627;16883 R002.0660;18375 R001.0629;18087 R002.0676;18843 R001.0631;21862 R002.0662;22501 R001.0633;21767 R002.0684;21859 R001.0635;21862 R002.0664;22501 R001.0637;25739 R002.0678;25794 R001.0639;26429 R002.0666;26467 R002.0641;18094 R002.0689;21870 R002.0643;18849 R002.0668;22508 R002.0645;25652 R002.0680;25799 R002.0647;25807 R002.0670;26473 R002.0649;25752 R002.0686;26435 R002.0651;25807 R002.0672;26473 R002.0653;27326 R002.0682;27362 R002.0655;27367 R002.0674;27389 R002.0657"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (12961) 67108864, degreeTerms% "04909 1;04912 -1;16233 -1;16876 -1;16883 -1;18375 -1;21767 -1;21859 -1;21862 -2;22501 -2;18087 -1;18843 -1;25739 -1;25794 -1;26429 -1;26467 -1;18094 -1;21870 -1;18849 -1;22508 -1;25752 -1;26435 -1;25807 -2;26473 -2;25652 -1;25799 -1;27326 -1;27362 -1;27367 -1;27389 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04912 R002.0687;16233 R002.0688;16876 R001.0627;16883 R002.0660;18375 R001.0629;18087 R002.0676;18843 R001.0631;21862 R002.0662;22501 R001.0633;21767 R002.0684;21859 R001.0635;21862 R002.0664;22501 R001.0637;25739 R002.0678;25794 R001.0639;26429 R002.0666;26467 R002.0641;18094 R002.0689;21870 R002.0643;18849 R002.0668;22508 R002.0645;25652 R002.0680;25799 R002.0647;25807 R002.0670;26473 R002.0649;25752 R002.0686;26435 R002.0651;25807 R002.0672;26473 R002.0653;27326 R002.0682;27362 R002.0655;27367 R002.0674;27389 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-418113) 33554432, degreeTerms% "04909 1;04911 -1;17925 -1;18084 -1;18087 -1;18843 -1;21767 -1;21859 -1;21862 -1;22501 -1;25621 -1;25648 -1;25739 -2;25794 -2;26429 -1;26467 -1;25625 -1;25744 -1;25652 -1;25799 -1;25752 -1;26435 -1;25807 -1;26473 -1;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04911 R002.0687;17925 R002.0675;18084 R001.0630;18087 R002.0676;18843 R001.0631;21767 R002.0661;21859 R001.0632;21862 R002.0662;22501 R001.0633;25621 R002.0677;25648 R001.0638;25739 R002.0678;25794 R001.0639;25739 R002.0665;25794 R002.0640;26429 R002.0666;26467 R002.0641;25625 R002.0679;25744 R002.0646;25652 R002.0680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R002.0670;26473 R002.0649;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-418113) 33554432, degreeTerms% "04909 1;04911 -1;17925 -1;18084 -1;21767 -1;21859 -1;18087 -1;18843 -1;21862 -1;22501 -1;25621 -1;25648 -1;25739 -2;25794 -2;26429 -1;26467 -1;25625 -1;25744 -1;25752 -1;26435 -1;25652 -1;25799 -1;25807 -1;26473 -1;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04911 R002.0687;17925 R002.0675;18084 R001.0630;18087 R002.0676;18843 R001.0631;21767 R002.0661;21859 R001.0632;21862 R002.0662;22501 R001.0633;25621 R002.0677;25648 R001.0638;25739 R002.0678;25794 R001.0639;25739 R002.0665;25794 R002.0640;26429 R002.0666;26467 R002.0641;25625 R002.0679;25744 R002.0646;25652 R002.0680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R002.0670;26473 R002.0649;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows04432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1557695) 33554432, degreeTerms% "04909 1;04910 -1;17931 -1;21773 -1;18094 -2;21870 -2;18849 -1;22508 -1;25625 -2;25744 -2;25652 -2;25799 -2;25752 -2;26435 -2;25807 -2;26473 -2;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04910 R002.0687;17931 R002.0690;21773 R002.0642;18094 R002.0689;21870 R002.0643;18094 R002.0667;21870 R002.0644;18849 R002.0668;22508 R002.0645;25625 R002.0679;25744 R002.0646;25652 R002.0680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R002.0670;26473 R002.0649;25625 R002.0685;25744 R002.0650;25752 R002.0686;26435 R002.0651;25652 R002.0671;25799 R002.0652;25807 R002.0672;26473 R002.0653;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-610269) 33554432, degreeTerms% "00341 1;00356 -1;00917 -1;01492 -1;01570 -1;02317 -1;02442 -1;02830 -1;02951 -1;03380 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00356 P001.0481;00917 P001.0523;01492 P002.0684;01570 P001.0525;02317 P002.0685;02442 P001.0577;02830 P001.0528;02951 P001.0529;03380 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1476209) 67108864, degreeTerms% "00341 1;00346 -1;01154 -1;01492 -1;02078 -1;02317 -1;02576 -1;02830 -1;03134 -1;03380 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00346 P001.0481;01154 P001.0572;01492 P002.0684;02078 P001.0532;02317 P002.0685;02576 P001.0573;02830 P001.0528;03134 P001.0534;03380 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-110155) 4194304, degreeTerms% "00341 1;00343 -1;01196 -1;01570 -1;02078 -1;02317 -1;02652 -1;02951 -1;03134 -1;03380 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00343 P001.0481;01196 P001.0535;01570 P001.0525;02078 P001.0532;02317 P002.0685;02652 P001.0536;02951 P001.0529;03134 P001.0534;03380 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-923665) 16777216, degreeTerms% "00341 1;00342 -1;01872 -1;02442 -1;02576 -1;02830 -1;02652 -1;02951 -1;03134 -1;03380 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00342 P001.0481;01872 P001.0537;02442 P001.0577;02576 P001.0573;02830 P001.0528;02652 P001.0536;02951 P001.0529;03134 P001.0534;03380 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-701571) 67108864, degreeTerms% "01189 1;01201 -1;04008 -1;05280 -1;04289 -1;05922 -1;05590 -1;08401 -1;06517 -1;08979 -1;06177 -1;08848 -1;06622 -1;09058 -1;09674 -1;10666 -1;10255 -1;10901 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01201 P002.0680;04008 P002.0652;04289 P002.0653;05280 P002.0654;05922 P002.0655;05590 P002.0656;06517 P002.0657;08401 P002.0658;08979 P002.0659;06177 P002.0660;06622 P002.0661;08848 P002.0662;09058 P002.0663;09674 P002.0664;10255 P002.0665;10666 P002.0666;10901 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1722505) 67108864, degreeTerms% "01189 1;01192 -1;04919 -1;05280 -1;05378 -1;05922 -1;08244 -1;08401 -1;08722 -1;08979 -1;08304 -1;08848 -1;08448 -1;09058 -1;10383 -1;10666 -1;10715 -1;10901 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01192 P002.0680;04919 P002.0688;05280 P002.0654;05378 P002.0669;05922 P002.0655;08244 P002.0689;08401 P002.0658;08722 P002.0671;08979 P002.0659;08304 P002.0672;08848 P002.0662;08448 P002.0673;09058 P002.0663;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1394607) 67108864, degreeTerms% "01189 1;01196 -1;04059 -1;04289 -1;05378 -1;05922 -1;06114 -1;06517 -1;08722 -1;08979 -1;05653 -1;06622 -1;08448 -1;09058 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01196 P002.0680;04059 P002.0681;04289 P002.0653;05378 P002.0669;05922 P002.0655;06114 P002.0677;06517 P002.0657;08722 P002.0671;08979 P002.0659;05653 P002.0682;06622 P002.0661;08448 P002.0673;09058 P002.0663;09714 P002.0679;10255 P002.0665;10715 P002.0675;10901 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (221793) 67108864, degreeTerms% "01189 1;01191 -1;05118 -1;05590 -1;08244 -1;08401 -1;06114 -1;06517 -1;08722 -1;08979 -1;09542 -1;09674 -1;10383 -1;10666 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01191 P002.0680;05118 P002.0676;05590 P002.0656;06114 P002.0677;06517 P002.0657;08244 P002.0689;08401 P002.0658;08722 P002.0671;08979 P002.0659;09542 P002.0678;09674 P002.0664;09714 P002.0679;10255 P002.0665;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5124565) 67108864, degreeTerms% "01189 1;01190 -1;05188 -1;06177 -1;08304 -1;08848 -1;05653 -1;06622 -1;08448 -1;09058 -1;09542 -1;09674 -1;10383 -1;10666 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01190 P002.0680;05188 P002.0683;06177 P002.0660;05653 P002.0682;06622 P002.0661;08304 P002.0672;08848 P002.0662;08448 P002.0673;09058 P002.0663;09542 P002.0678;09674 P002.0664;09714 P002.0679;10255 P002.0665;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (165865) 67108864, degreeTerms% "01147 1;01159 -1;03983 -1;04269 -1;05238 -1;05898 -1;05513 -1;06426 -1;08360 -1;08931 -1;06089 -1;06440 -1;08694 -1;08952 -1;09625 -1;10227 -1;10638 -1;10887 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01159 P002.0680;03983 P002.0652;04269 R001.0623;05238 P002.0654;05898 R001.0624;05513 P002.0656;06426 P002.0657;08360 P002.0658;08931 P002.0659;06089 P002.0660;06440 P002.0661;08694 P002.0662;08952 P002.0663;09625 P002.0664;10227 P002.0665;10638 P002.0666;10887 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-65201) 33554432, degreeTerms% "01147 1;01154 -1;03995 -1;04269 -1;05252 -1;05898 -1;06083 -1;06426 -1;08673 -1;08931 -1;05520 -1;06440 -1;08374 -1;08952 -1;09639 -1;10227 -1;10652 -1;10887 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01154 P002.0680;03995 P002.0681;04269 R001.0623;05252 P002.0669;05898 R001.0624;06083 P002.0677;06426 P002.0657;08673 P002.0671;08931 P002.0659;05520 P002.0682;06440 P002.0661;08374 P002.0673;08952 P002.0663;09639 P002.0679;10227 P002.0665;10652 P002.0675;10887 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1202239) 67108864, degreeTerms% "01147 1;01150 -1;04918 -1;05238 -1;05252 -1;05898 -1;08242 -1;08360 -1;08673 -1;08931 -1;08256 -1;08694 -1;08374 -1;08952 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01150 P002.0680;04918 P002.0668;05238 P002.0654;05252 P002.0669;05898 R001.0624;08242 P002.0670;08360 P002.0658;08673 P002.0671;08931 P002.0659;08256 P002.0672;08694 P002.0662;08374 P002.0673;08952 P002.0663;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-147039) 33554432, degreeTerms% "01147 1;01149 -1;05083 -1;05513 -1;06083 -1;06426 -1;08242 -1;08360 -1;08673 -1;08931 -1;09514 -1;09625 -1;09639 -1;10227 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01149 P002.0680;05083 P002.0676;05513 P002.0656;06083 P002.0677;06426 P002.0657;08242 P002.0670;08360 P002.0658;08673 P002.0671;08931 P002.0659;09514 P002.0678;09625 P002.0664;09639 P002.0679;10227 P002.0665;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-804623) 16777216, degreeTerms% "01147 1;01148 -1;05090 -1;06089 -1;05520 -1;06440 -1;08256 -1;08694 -1;08374 -1;08952 -1;09514 -1;09625 -1;09639 -1;10227 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01148 P002.0680;05090 P002.0683;06089 P002.0660;05520 P002.0682;06440 P002.0661;08256 P002.0672;08694 P002.0662;08374 P002.0673;08952 P002.0663;09514 P002.0678;09625 P002.0664;09639 P002.0679;10227 P002.0665;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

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
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1525753) 67108864, degreeTerms% "04914 1;04920 -1;16232 -1;16878 -1;16882 -1;18377 -1;18086 -1;18844 -1;21861 -1;22502 -1;18093 -1;21869 -1;18848 -1;22507 -1;25649 -1;25795 -1;25803 -1;26468 -1;21775 -1;21873 -1;21891 -1;22512 -1;25745 -1;25800 -1;26436 -1;26474 -1;25778 -1;26456 -1;25833 -1;26494 -1;27325 -1;27363 -1;27366 -1;27390 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04920 R002.0658;16232 R001.0626;16878 R001.0627;16882 R001.0628;18377 R001.0629;18086 R001.0630;18844 R001.0631;21861 R001.0632;22502 R001.0633;18093 R001.0634;21869 R001.0635;18848 R001.0636;22507 R001.0637;25649 R001.0638;25795 R001.0639;25803 R002.0640;26468 R002.0641;21775 R002.0642;21873 R002.0643;21891 R002.0644;22512 R002.0645;25745 R002.0646;25800 R002.0647;26436 R002.0648;26474 R002.0649;25778 R002.0650;26456 R002.0651;25833 R002.0652;26494 R002.0653;27325 R002.0654;27363 R002.0655;27366 R002.0656;27390 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-105053) 16777216, degreeTerms% "04914 1;04919 -1;16234 -1;16878 -1;16886 -1;18377 -1;18088 -1;18844 -1;21863 -1;22502 -1;21772 -1;21869 -1;21889 -1;22507 -1;25740 -1;25795 -1;26430 -1;26468 -1;18096 -1;21873 -1;18852 -1;22512 -1;25653 -1;25800 -1;25809 -1;26474 -1;25779 -1;26456 -1;25834 -1;26494 -1;27327 -1;27363 -1;27369 -1;27390 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04919 R002.0658;16234 R002.0688;16878 R001.0627;16886 R002.0660;18377 R001.0629;18088 R002.0676;18844 R001.0631;21863 R002.0662;22502 R001.0633;21772 R002.0684;21869 R001.0635;21889 R002.0664;22507 R001.0637;25740 R002.0678;25795 R001.0639;26430 R002.0666;26468 R002.0641;18096 R002.0689;21873 R002.0643;18852 R002.0668;22512 R002.0645;25653 R002.0680;25800 R002.0647;25809 R002.0670;26474 R002.0649;25779 R002.0686;26456 R002.0651;25834 R002.0672;26494 R002.0653;27327 R002.0682;27363 R002.0655;27369 R002.0674;27390 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1570191) 67108864, degreeTerms% "04914 1;04918 -1;16241 -1;16882 -1;16886 -1;18377 -1;21768 -1;21861 -1;21863 -1;22502 -1;18110 -1;18848 -1;21889 -1;22507 -1;25748 -1;25803 -1;26430 -1;26468 -1;18111 -1;21891 -1;18852 -1;22512 -1;25754 -1;26436 -1;25809 -1;26474 -1;25665 -1;25833 -1;25834 -1;26494 -1;27333 -1;27366 -1;27369 -1;27390 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04918 R002.0658;16241 R002.0659;16882 R001.0628;16886 R002.0660;18377 R001.0629;21768 R002.0661;21861 R001.0632;21863 R002.0662;22502 R001.0633;18110 R002.0663;18848 R001.0636;21889 R002.0664;22507 R001.0637;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;18111 R002.0667;21891 R002.0644;18852 R002.0668;22512 R002.0645;25754 R002.0669;26436 R002.0648;25809 R002.0670;26474 R002.0649;25665 R002.0671;25833 R002.0652;25834 R002.0672;26494 R002.0653;27333 R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-306615) 33554432, degreeTerms% "04914 1;04917 -1;17926 -1;18086 -1;18088 -1;18844 -1;21768 -1;21861 -1;21863 -1;22502 -1;25622 -1;25649 -1;25740 -1;25795 -1;25748 -1;25803 -1;26430 -1;26468 -1;25626 -1;25745 -1;25653 -1;25800 -1;25754 -1;26436 -1;25809 -1;26474 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;27366 -1;27369 -1;27390 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04917 R002.0658;17926 R002.0675;18086 R001.0630;18088 R002.0676;18844 R001.0631;21768 R002.0661;21861 R001.0632;21863 R002.0662;22502 R001.0633;25622 R002.0677;25649 R001.0638;25740 R002.0678;25795 R001.0639;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;25626 R002.0679;25745 R002.0646;25653 R002.0680;25800 R002.0647;25754 R002.0669;26436 R002.0648;25809 R002.0670;26474 R002.0649;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14253) 67108864, degreeTerms% "04914 1;04916 -1;17930 -1;18093 -1;21772 -1;21869 -1;18110 -1;18848 -1;21889 -1;22507 -1;25622 -1;25649 -1;25740 -1;25795 -1;25748 -1;25803 -1;26430 -1;26468 -1;25638 -1;25778 -1;25779 -1;26456 -1;25665 -1;25833 -1;25834 -1;26494 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;27366 -1;27369 -1;27390 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04916 R002.0658;17930 R002.0683;18093 R001.0634;21772 R002.0684;21869 R001.0635;18110 R002.0663;18848 R001.0636;21889 R002.0664;22507 R001.0637;25622 R002.0677;25649 R001.0638;25740 R002.0678;25795 R001.0639;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;25638 R002.0685;25778 R002.0650;25779 R002.0686;26456 R002.0651;25665 R002.0671;25833 R002.0652;25834 R002.0672;26494 R002.0653;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-686377) 33554432, degreeTerms% "04914 1;04915 -1;17933 -1;21775 -1;18096 -1;21873 -1;18111 -1;21891 -1;18852 -1;22512 -1;25626 -1;25745 -1;25653 -1;25800 -1;25754 -1;26436 -1;25809 -1;26474 -1;25638 -1;25778 -1;25779 -1;26456 -1;25665 -1;25833 -1;25834 -1;26494 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;27366 -1;27369 -1;27390 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04915 R002.0658;17933 R002.0690;21775 R002.0642;18096 R002.0689;21873 R002.0643;18111 R002.0667;21891 R002.0644;18852 R002.0668;22512 R002.0645;25626 R002.0679;25745 R002.0646;25653 R002.0680;25800 R002.0647;25754 R002.0669;26436 R002.0648;25809 R002.0670;26474 R002.0649;25638 R002.0685;25778 R002.0650;25779 R002.0686;26456 R002.0651;25665 R002.0671;25833 R002.0652;25834 R002.0672;26494 R002.0653;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (12777) 4194304, degreeTerms% "00432 1;00434 -1;01235 -1;02175 -1;01649 -1;02382 -1;02686 -1;03252 -1;02990 -1;03498 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00434 P001.0571;01235 P001.0531;01649 P001.0524;02175 P001.0532;02382 P001.0526;02686 P001.0573;02990 P001.0528;03252 P001.0534;03498 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (12777) 4194304, degreeTerms% "00432 1;00434 -1;01235 -1;02175 -1;01649 -1;02382 -1;02686 -1;03252 -1;02990 -1;03498 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (389173) 16777216, degreeTerms% "00432 1;00441 -1;00979 -1;01649 -2;02382 -1;02483 -1;02990 -2;03498 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00441 P001.0481;00979 P001.0523;01649 P001.0524;01649 P001.0525;02382 P001.0526;02483 P001.0577;02990 P001.0528;02990 P001.0570;03498 P001.0530"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1915925) 67108864, degreeTerms% "00432 1;00433 -1;01891 -1;02686 -2;03252 -1;02483 -1;02990 -2;03498 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00433 P001.0481;01891 P001.0537;02483 P001.0577;02686 P001.0573;02990 P001.0528;02686 P001.0536;02990 P001.0570;03252 P001.0534;03498 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8892905) 67108864, degreeTerms% "01223 1;01226 -1;04925 -1;05294 -1;05350 -1;05938 -1;08265 -1;08414 -1;08743 -1;08998 -1;08282 -1;08778 -1;08427 -1;09017 -1;10395 -1;10680 -1;10694 -1;10913 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01226 P002.0680;04925 P002.0688;05294 P002.0654;05350 P002.0669;05938 P002.0655;08265 P002.0689;08414 P002.0658;08743 P002.0671;08998 P002.0659;08282 P002.0672;08778 P002.0662;08427 P002.0673;09017 P002.0663;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4887577) 67108864, degreeTerms% "01223 1;01235 -1;04020 -1;05294 -1;04305 -1;05938 -1;05597 -1;08414 -1;06531 -1;08998 -1;06152 -1;08778 -1;06573 -1;09017 -1;09694 -1;10680 -1;10265 -1;10913 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01235 P002.0680;04020 P002.0652;04305 P002.0653;05294 P002.0654;05938 P002.0655;05597 P002.0656;06531 P002.0657;08414 P002.0658;08998 P002.0659;06152 P002.0660;06573 P002.0661;08778 P002.0662;09017 P002.0663;09694 P002.0686;10265 P002.0693;10680 P002.0666;10913 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2236523) 67108864, degreeTerms% "01223 1;01230 -1;04040 -1;05350 -1;04305 -1;05938 -1;06120 -1;08743 -1;06531 -1;08998 -1;05632 -1;08427 -1;06573 -1;09017 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01230 P002.0680;04040 P002.0681;04305 P002.0653;05350 P002.0669;05938 P002.0655;06120 P002.0677;06531 P002.0657;08743 P002.0671;08998 P002.0659;05632 P002.0682;06573 P002.0661;08427 P002.0673;09017 P002.0663;09686 P002.0679;10265 P002.0693;10694 P002.0675;10913 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7258191) 67108864, degreeTerms% "01223 1;01225 -1;05125 -1;08265 -1;05597 -1;08414 -1;06120 -1;08743 -1;06531 -1;08998 -1;09554 -1;10395 -1;09694 -1;10680 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01225 P002.0680;05125 P002.0676;05597 P002.0656;06120 P002.0677;06531 P002.0657;08265 P002.0689;08414 P002.0658;08743 P002.0671;08998 P002.0659;09554 P002.0694;09694 P002.0686;09686 P002.0679;10265 P002.0693;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-13325469) 67108864, degreeTerms% "01223 1;01224 -1;05167 -1;08282 -1;06152 -1;08778 -1;05632 -1;08427 -1;06573 -1;09017 -1;09554 -1;10395 -1;09694 -1;10680 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01224 P002.0680;05167 P002.0683;06152 P002.0660;05632 P002.0682;06573 P002.0661;08282 P002.0672;08778 P002.0662;08427 P002.0673;09017 P002.0663;09554 P002.0694;09694 P002.0686;09686 P002.0679;10265 P002.0693;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (115051) 67108864, degreeTerms% "04921 1;04925 -1;16235 -1;16879 -1;16885 -1;18379 -1;18089 -1;18845 -1;21865 -1;22504 -1;18095 -1;21871 -2;18851 -1;22510 -2;25654 -1;25801 -2;25808 -1;26475 -2;21774 -1;21883 -1;25746 -1;26437 -1;25759 -1;26441 -1;25814 -1;26479 -1;27328 -1;27364 -1;27368 -1;27391 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04925 R001.0625;16235 R001.0626;16879 R001.0627;16885 R001.0628;18379 R001.0629;18089 R001.0630;18845 R001.0631;21865 R001.0632;22504 R001.0633;18095 R001.0634;21871 R001.0635;18851 R001.0636;22510 R001.0637;25654 R001.0638;25801 R001.0639;25808 R002.0640;26475 R002.0641;21774 R002.0642;21871 R002.0643;21883 R002.0644;22510 R002.0645;25746 R002.0646;25801 R002.0647;26437 R002.0648;26475 R002.0649;25759 R002.0650;26441 R002.0651;25814 R002.0652;26479 R002.0653;27328 R002.0654;27364 R002.0655;27368 R002.0656;27391 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (115051) 67108864, degreeTerms% "04921 1;04925 -1;16235 -1;16879 -1;16885 -1;18379 -1;18089 -1;18845 -1;21865 -1;22504 -1;21774 -1;21871 -2;21883 -1;22510 -2;25746 -1;25801 -2;26437 -1;26475 -2;18095 -1;18851 -1;25654 -1;25808 -1;25759 -1;26441 -1;25814 -1;26479 -1;27328 -1;27364 -1;27368 -1;27391 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04925 R001.0625;16235 R001.0626;16879 R001.0627;16885 R001.0628;18379 R001.0629;18089 R001.0630;18845 R001.0631;21865 R001.0632;22504 R001.0633;18095 R001.0634;21871 R001.0635;18851 R001.0636;22510 R001.0637;25654 R001.0638;25801 R001.0639;25808 R002.0640;26475 R002.0641;21774 R002.0642;21871 R002.0643;21883 R002.0644;22510 R002.0645;25746 R002.0646;25801 R002.0647;26437 R002.0648;26475 R002.0649;25759 R002.0650;26441 R002.0651;25814 R002.0652;26479 R002.0653;27328 R002.0654;27364 R002.0655;27368 R002.0656;27391 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04464
end
