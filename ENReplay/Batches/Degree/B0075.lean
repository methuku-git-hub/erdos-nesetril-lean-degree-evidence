module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R002
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P005

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1142661) 33554432, degreeTerms% "01433 1;01435 -1;05043 -1;05663 -1;07456 -1;08476 -1;06351 -1;06783 -1;09163 -1;09354 -1;09791 -1;10040 -1;10966 -1;11073 -1;10383 -1;10715 -1;11252 -1;11477 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01435 P002.0708;05043 P005.1766;05663 P002.0715;06351 P002.0729;06783 P002.0716;07456 P002.0736;08476 P002.0717;09163 P002.0730;09354 P002.0718;09791 P002.0759;10040 P002.0723;10383 P002.0748;10715 P002.0724;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-922645) 33554432, degreeTerms% "01433 1;01443 -1;04124 -1;05663 -1;05661 -1;08476 -1;04369 -1;06783 -1;06781 -1;09354 -1;07282 -1;10040 -1;10039 -1;11073 -1;07849 -1;10715 -1;10714 -1;11477 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01443 P002.0708;04124 P002.0711;04369 P002.0712;05661 P002.0713;06781 P002.0714;05663 P002.0715;06783 P002.0716;08476 P002.0717;09354 P002.0718;07282 P002.0719;07849 P002.0720;10039 P002.0721;10714 P002.0722;10040 P002.0723;10715 P002.0724;11073 P002.0725;11477 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (690535) 16777216, degreeTerms% "01433 1;01436 -1;05041 -1;07456 -1;05661 -1;08476 -1;06349 -1;09163 -1;06781 -1;09354 -1;09789 -1;10966 -1;10039 -1;11073 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01436 P002.0708;05041 P002.0751;05661 P002.0713;06349 P002.0728;06781 P002.0714;07456 P002.0736;08476 P002.0717;09163 P002.0730;09354 P002.0718;09789 P002.0737;10039 P002.0721;10381 P002.0732;10714 P002.0722;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3523989) 33554432, degreeTerms% "01433 1;01439 -1;04219 -1;06351 -1;04369 -1;06783 -1;06349 -1;09163 -1;06781 -1;09354 -1;07602 -1;10383 -1;07849 -1;10715 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01439 P002.0708;04219 P002.0760;04369 P002.0712;06349 P002.0728;06781 P002.0714;06351 P002.0729;06783 P002.0716;09163 P002.0730;09354 P002.0718;07602 P002.0764;07849 P002.0720;10381 P002.0732;10714 P002.0722;10383 P002.0748;10715 P002.0724;11252 P002.0734;11477 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-81303) 67108864, degreeTerms% "01433 1;01434 -1;07079 -1;09791 -1;07282 -1;10040 -1;09789 -1;10966 -1;10039 -1;11073 -1;07602 -1;10383 -1;07849 -1;10715 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01434 P002.0708;07079 P002.0741;07282 P002.0719;07602 P002.0764;07849 P002.0720;09789 P002.0737;10039 P002.0721;10381 P002.0732;10714 P002.0722;09791 P002.0759;10040 P002.0723;10383 P002.0748;10715 P002.0724;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1743537) 67108864, degreeTerms% "01333 1;01347 -1;04088 -1;05579 -1;04338 -1;06732 -1;05521 -1;08375 -1;06684 -1;09260 -1;07258 -1;09942 -1;07802 -1;10575 -1;09892 -1;11035 -1;10518 -1;11443 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01347 P002.0708;04088 P002.0711;04338 R002.0845;05521 P002.0713;06684 P002.0714;05579 P002.0715;06732 R002.0846;08375 P002.0717;09260 P002.0718;07258 P002.0719;07802 P002.0720;09892 P002.0721;10518 P002.0722;09942 P002.0723;10575 P002.0724;11035 P002.0725;11443 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (675127) 67108864, degreeTerms% "01333 1;01335 -1;05042 -1;05579 -1;06288 -1;06732 -1;07418 -1;08375 -1;09113 -1;09260 -1;09788 -1;09942 -1;10350 -1;10575 -1;10944 -1;11035 -1;11218 -1;11443 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01335 P002.0708;05042 P002.0739;05579 P002.0715;06288 P002.0729;06732 R002.0846;07418 P002.0736;08375 P002.0717;09113 P002.0730;09260 P002.0718;09788 P002.0740;09942 P002.0723;10350 P002.0733;10575 P002.0724;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2558149) 33554432, degreeTerms% "01333 1;01342 -1;04231 -1;04338 -1;06288 -1;06732 -1;06230 -1;06684 -1;09113 -1;09260 -1;07608 -1;07802 -1;10350 -1;10575 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01342 P002.0708;04231 P002.0727;04338 R002.0845;06230 P002.0728;06684 P002.0714;06288 P002.0729;06732 R002.0846;09113 P002.0730;09260 P002.0718;07608 P002.0731;07802 P002.0720;10294 P002.0732;10518 P002.0722;10350 P002.0733;10575 P002.0724;11218 P002.0734;11443 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (214277) 67108864, degreeTerms% "01333 1;01338 -1;04998 -1;05521 -1;07418 -1;08375 -1;06230 -1;06684 -1;09113 -1;09260 -1;09751 -1;09892 -1;10944 -1;11035 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01338 P002.0708;04998 P002.0751;05521 P002.0713;06230 P002.0728;06684 P002.0714;07418 P002.0736;08375 P002.0717;09113 P002.0730;09260 P002.0718;09751 P002.0737;09892 P002.0721;10294 P002.0732;10518 P002.0722;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-711465) 8388608, degreeTerms% "01333 1;01334 -1;07051 -1;07258 -1;09788 -1;09942 -1;07608 -1;07802 -1;10350 -1;10575 -1;09751 -1;09892 -1;10944 -1;11035 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01334 P002.0708;07051 P002.0741;07258 P002.0719;07608 P002.0731;07802 P002.0720;09751 P002.0737;09892 P002.0721;10294 P002.0732;10518 P002.0722;09788 P002.0740;09942 P002.0723;10350 P002.0733;10575 P002.0724;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-392695) 33554432, degreeTerms% "05037 1;05043 -1;16270 -1;16923 -1;17066 -1;18490 -1;18032 -1;18501 -1;21939 -1;22568 -1;18288 -1;22246 -1;19210 -1;22822 -1;25653 -1;25809 -1;26131 -1;26681 -1;22098 -1;22257 -1;24783 -1;25827 -1;22735 -1;22832 -1;26648 -1;26714 -1;27487 -1;27752 -1;27802 -1;27923 -1;27864 -1;27930 -1;28020 -1;28069 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05043 R002.0834;16270 R002.0778;16923 R002.0779;17066 R002.0780;18490 R002.0781;18032 R002.0782;18501 R002.0783;21939 R002.0784;22568 R002.0785;18288 R002.0835;22246 R002.0787;19210 R002.0788;22822 R002.0789;25653 R002.0790;25809 R002.0791;26131 R002.0792;26681 R002.0793;22098 R002.0794;22257 R002.0795;24783 R002.0796;25827 R002.0797;22735 R002.0798;22832 R002.0799;26648 R002.0800;26714 R002.0801;27487 R002.0802;27752 R002.0803;27802 R002.0804;27923 R002.0805;27864 R002.0806;27930 R002.0807;28020 R002.0808;28069 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-372387) 4194304, degreeTerms% "05037 1;05042 -1;16278 -1;16923 -1;18047 -1;18490 -1;17074 -1;18501 -1;21949 -1;22568 -1;22089 -1;22246 -1;22722 -1;22822 -1;24788 -1;25809 -1;26615 -1;26681 -1;18293 -1;22257 -1;25663 -1;25827 -1;19218 -1;22832 -1;26156 -1;26714 -1;27505 -1;27752 -1;27857 -1;27923 -1;27810 -1;27930 -1;28027 -1;28069 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05042 R002.0834;16278 R002.0836;16923 R002.0779;18047 R002.0811;18490 R002.0781;17074 R002.0837;18501 R002.0783;21949 R002.0813;22568 R002.0785;22089 R002.0827;22246 R002.0787;22722 R002.0815;22822 R002.0789;24788 R002.0829;25809 R002.0791;26615 R002.0817;26681 R002.0793;18293 R002.0838;22257 R002.0795;25663 R002.0839;25827 R002.0797;19218 R002.0840;22832 R002.0799;26156 R002.0821;26714 R002.0801;27505 R002.0831;27752 R002.0803;27857 R002.0823;27923 R002.0805;27810 R002.0833;27930 R002.0807;28027 R002.0825;28069 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-19475353) 67108864, degreeTerms% "05037 1;05041 -1;16868 -1;17066 -1;18047 -1;18490 -1;21810 -1;21939 -1;21949 -1;22568 -1;19029 -1;19210 -1;22722 -1;22822 -1;26076 -1;26131 -1;26615 -1;26681 -1;24642 -1;24783 -1;25663 -1;25827 -1;26101 -1;26648 -1;26156 -1;26714 -1;27771 -1;27802 -1;27857 -1;27923 -1;27960 -1;28020 -1;28027 -1;28069 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05041 R002.0834;16868 R002.0810;17066 R002.0780;18047 R002.0811;18490 R002.0781;21810 R002.0812;21939 R002.0784;21949 R002.0813;22568 R002.0785;19029 R002.0814;19210 R002.0788;22722 R002.0815;22822 R002.0789;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;24642 R002.0818;24783 R002.0796;25663 R002.0839;25827 R002.0797;26101 R002.0820;26648 R002.0800;26156 R002.0821;26714 R002.0801;27771 R002.0822;27802 R002.0804;27857 R002.0823;27923 R002.0805;27960 R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-810387) 8388608, degreeTerms% "05037 1;05040 -1;16860 -1;18032 -1;17074 -1;18501 -1;21810 -1;21939 -1;21949 -1;22568 -1;24629 -1;25653 -1;24788 -1;25809 -1;26076 -1;26131 -1;26615 -1;26681 -1;19040 -1;22735 -1;19218 -1;22832 -1;26101 -1;26648 -1;26156 -1;26714 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;28020 -1;28027 -1;28069 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05040 R002.0834;16860 R002.0847;18032 R002.0782;17074 R002.0837;18501 R002.0783;21810 R002.0812;21939 R002.0784;21949 R002.0813;22568 R002.0785;24629 R002.0848;25653 R002.0790;24788 R002.0829;25809 R002.0791;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;19040 R002.0842;22735 R002.0798;19218 R002.0840;22832 R002.0799;26101 R002.0820;26648 R002.0800;26156 R002.0821;26714 R002.0801;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5344423) 67108864, degreeTerms% "05037 1;05039 -1;18067 -1;18288 -1;22089 -1;22246 -1;19029 -1;19210 -1;22722 -1;22822 -1;24629 -1;25653 -1;24788 -1;25809 -1;26076 -1;26131 -1;26615 -1;26681 -1;27454 -1;27487 -1;27505 -1;27752 -1;27771 -1;27802 -1;27857 -1;27923 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;28020 -1;28027 -1;28069 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05039 R002.0834;18067 R002.0826;18288 R002.0835;22089 R002.0827;22246 R002.0787;19029 R002.0814;19210 R002.0788;22722 R002.0815;22822 R002.0789;24629 R002.0848;25653 R002.0790;24788 R002.0829;25809 R002.0791;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;27454 R002.0830;27487 R002.0802;27505 R002.0831;27752 R002.0803;27771 R002.0822;27802 R002.0804;27857 R002.0823;27923 R002.0805;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (827209) 67108864, degreeTerms% "05037 1;05038 -1;18081 -1;22098 -1;18293 -1;22257 -1;24642 -1;24783 -1;25663 -1;25827 -1;19040 -1;22735 -1;19218 -1;22832 -1;26101 -1;26648 -1;26156 -1;26714 -1;27454 -1;27487 -1;27505 -1;27752 -1;27771 -1;27802 -1;27857 -1;27923 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;28020 -1;28027 -1;28069 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05038 R002.0834;18081 R002.0843;22098 R002.0794;18293 R002.0838;22257 R002.0795;24642 R002.0818;24783 R002.0796;25663 R002.0839;25827 R002.0797;19040 R002.0842;22735 R002.0798;19218 R002.0840;22832 R002.0799;26101 R002.0820;26648 R002.0800;26156 R002.0821;26714 R002.0801;27454 R002.0830;27487 R002.0802;27505 R002.0831;27752 R002.0803;27771 R002.0822;27802 R002.0804;27857 R002.0823;27923 R002.0805;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1412403) 67108864, degreeTerms% "01375 1;01385 -1;04101 -1;05621 -1;04351 -1;06744 -1;05619 -1;08422 -1;06743 -1;09274 -1;07216 -1;09949 -1;07750 -1;10582 -1;09948 -1;11049 -1;10581 -1;11457 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01385 P002.0708;04101 P002.0711;04351 R002.0845;05619 P002.0713;06743 P002.0714;05621 P002.0715;06744 R002.0846;08422 P002.0717;09274 P002.0718;07216 P002.0719;07750 P002.0720;09948 P002.0721;10581 P002.0722;09949 P002.0723;10582 P002.0724;11049 P002.0725;11457 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3235029) 67108864, degreeTerms% "01375 1;01377 -1;05049 -1;05621 -1;06302 -1;06744 -1;07473 -1;08422 -1;09127 -1;09274 -1;09761 -1;09949 -1;10310 -1;10582 -1;10958 -1;11049 -1;11232 -1;11457 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01377 P002.0708;05049 P002.0739;05621 P002.0715;06302 P002.0729;06744 R002.0846;07473 P002.0736;08422 P002.0717;09127 P002.0730;09274 P002.0718;09761 P002.0750;09949 P002.0723;10310 P002.0748;10582 P002.0724;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-410951) 16777216, degreeTerms% "01375 1;01381 -1;04248 -1;04351 -1;06302 -1;06744 -1;06300 -1;06743 -1;09127 -1;09274 -1;07565 -1;07750 -1;10310 -1;10582 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01381 P002.0708;04248 P002.0727;04351 R002.0845;06300 P002.0728;06743 P002.0714;06302 P002.0729;06744 R002.0846;09127 P002.0730;09274 P002.0718;07565 P002.0731;07750 P002.0720;10308 P002.0732;10581 P002.0722;10310 P002.0748;10582 P002.0724;11232 P002.0734;11457 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3303917) 33554432, degreeTerms% "01375 1;01378 -1;05047 -1;05619 -1;07473 -1;08422 -1;06300 -1;06743 -1;09127 -1;09274 -1;09759 -1;09948 -1;10958 -1;11049 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01378 P002.0708;05047 P002.0735;05619 P002.0713;06300 P002.0728;06743 P002.0714;07473 P002.0736;08422 P002.0717;09127 P002.0730;09274 P002.0718;09759 P002.0749;09948 P002.0721;10308 P002.0732;10581 P002.0722;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-688679) 8388608, degreeTerms% "01375 1;01376 -1;07012 -1;07216 -1;09761 -1;09949 -1;07565 -1;07750 -1;10310 -1;10582 -1;09759 -1;09948 -1;10958 -1;11049 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01376 P002.0708;07012 P002.0741;07216 P002.0719;07565 P002.0731;07750 P002.0720;09759 P002.0749;09948 P002.0721;10308 P002.0732;10581 P002.0722;09761 P002.0750;09949 P002.0723;10310 P002.0748;10582 P002.0724;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5646093) 67108864, degreeTerms% "05044 1;05050 -1;16271 -1;16929 -1;17069 -1;18491 -1;18040 -1;18506 -1;21942 -1;22569 -1;18289 -1;22250 -1;19212 -1;22825 -1;25655 -1;25810 -1;26133 -1;26682 -1;22104 -1;22268 -1;24773 -1;25828 -1;22751 -1;22841 -1;26649 -1;26715 -1;27489 -1;27753 -1;27804 -1;27924 -1;27865 -1;27931 -1;28021 -1;28070 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05050 R002.0834;16271 R002.0778;16929 R002.0779;17069 R002.0780;18491 R002.0781;18040 R002.0782;18506 R002.0783;21942 R002.0784;22569 R002.0785;18289 R002.0786;22250 R002.0787;19212 R002.0788;22825 R002.0789;25655 R002.0790;25810 R002.0791;26133 R002.0792;26682 R002.0793;22104 R002.0794;22268 R002.0795;24773 R002.0796;25828 R002.0797;22751 R002.0798;22841 R002.0799;26649 R002.0800;26715 R002.0801;27489 R002.0802;27753 R002.0803;27804 R002.0804;27924 R002.0805;27865 R002.0806;27931 R002.0807;28021 R002.0808;28070 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1141501) 67108864, degreeTerms% "05044 1;05049 -1;16279 -1;16929 -1;18049 -1;18491 -1;17079 -1;18506 -1;21951 -1;22569 -1;22092 -1;22250 -1;22726 -1;22825 -1;24798 -1;25810 -1;26616 -1;26682 -1;18292 -1;22268 -1;25659 -1;25828 -1;19223 -1;22841 -1;26160 -1;26715 -1;27509 -1;27753 -1;27858 -1;27924 -1;27811 -1;27931 -1;28028 -1;28070 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05049 R002.0834;16279 R002.0836;16929 R002.0779;18049 R002.0811;18491 R002.0781;17079 R002.0837;18506 R002.0783;21951 R002.0813;22569 R002.0785;22092 R002.0827;22250 R002.0787;22726 R002.0815;22825 R002.0789;24798 R002.0829;25810 R002.0791;26616 R002.0817;26682 R002.0793;18292 R002.0844;22268 R002.0795;25659 R002.0819;25828 R002.0797;19223 R002.0840;22841 R002.0799;26160 R002.0821;26715 R002.0801;27509 R002.0831;27753 R002.0803;27858 R002.0823;27924 R002.0805;27811 R002.0849;27931 R002.0807;28028 R002.0825;28070 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-402841) 33554432, degreeTerms% "05044 1;05048 -1;16871 -1;17069 -1;18049 -1;18491 -1;21813 -1;21942 -1;21951 -1;22569 -1;19032 -1;19212 -1;22726 -1;22825 -1;26078 -1;26133 -1;26616 -1;26682 -1;24635 -1;24773 -1;25659 -1;25828 -1;26105 -1;26649 -1;26160 -1;26715 -1;27773 -1;27804 -1;27858 -1;27924 -1;27961 -1;28021 -1;28028 -1;28070 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05048 R002.0834;16871 R002.0810;17069 R002.0780;18049 R002.0811;18491 R002.0781;21813 R002.0812;21942 R002.0784;21951 R002.0813;22569 R002.0785;19032 R002.0814;19212 R002.0788;22726 R002.0815;22825 R002.0789;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;24635 R002.0818;24773 R002.0796;25659 R002.0819;25828 R002.0797;26105 R002.0820;26649 R002.0800;26160 R002.0821;26715 R002.0801;27773 R002.0822;27804 R002.0804;27858 R002.0823;27924 R002.0805;27961 R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1704913) 67108864, degreeTerms% "05044 1;05047 -1;16874 -1;18040 -1;17079 -1;18506 -1;21813 -1;21942 -1;21951 -1;22569 -1;24645 -1;25655 -1;24798 -1;25810 -1;26078 -1;26133 -1;26616 -1;26682 -1;19050 -1;22751 -1;19223 -1;22841 -1;26105 -1;26649 -1;26160 -1;26715 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28021 -1;28028 -1;28070 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05047 R002.0834;16874 R002.0841;18040 R002.0782;17079 R002.0837;18506 R002.0783;21813 R002.0812;21942 R002.0784;21951 R002.0813;22569 R002.0785;24645 R002.0828;25655 R002.0790;24798 R002.0829;25810 R002.0791;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;19050 R002.0842;22751 R002.0798;19223 R002.0840;22841 R002.0799;26105 R002.0820;26649 R002.0800;26160 R002.0821;26715 R002.0801;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4529555) 67108864, degreeTerms% "05044 1;05046 -1;18068 -1;18289 -1;22092 -1;22250 -1;19032 -1;19212 -1;22726 -1;22825 -1;24645 -1;25655 -1;24798 -1;25810 -1;26078 -1;26133 -1;26616 -1;26682 -1;27456 -1;27489 -1;27509 -1;27753 -1;27773 -1;27804 -1;27858 -1;27924 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28021 -1;28028 -1;28070 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05046 R002.0834;18068 R002.0826;18289 R002.0786;22092 R002.0827;22250 R002.0787;19032 R002.0814;19212 R002.0788;22726 R002.0815;22825 R002.0789;24645 R002.0828;25655 R002.0790;24798 R002.0829;25810 R002.0791;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;27456 R002.0830;27489 R002.0802;27509 R002.0831;27753 R002.0803;27773 R002.0822;27804 R002.0804;27858 R002.0823;27924 R002.0805;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-590745) 33554432, degreeTerms% "05044 1;05045 -1;18073 -1;22104 -1;18292 -1;22268 -1;24635 -1;24773 -1;25659 -1;25828 -1;19050 -1;22751 -1;19223 -1;22841 -1;26105 -1;26649 -1;26160 -1;26715 -1;27456 -1;27489 -1;27509 -1;27753 -1;27773 -1;27804 -1;27858 -1;27924 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28021 -1;28028 -1;28070 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05045 R002.0834;18073 R002.0843;22104 R002.0794;18292 R002.0844;22268 R002.0795;24635 R002.0818;24773 R002.0796;25659 R002.0819;25828 R002.0797;19050 R002.0842;22751 R002.0798;19223 R002.0840;22841 R002.0799;26105 R002.0820;26649 R002.0800;26160 R002.0821;26715 R002.0801;27456 R002.0830;27489 R002.0802;27509 R002.0831;27753 R002.0803;27773 R002.0822;27804 R002.0804;27858 R002.0823;27924 R002.0805;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (782589) 33554432, degreeTerms% "05051 1;05054 -1;16274 -1;16930 -1;17072 -1;18494 -2;18042 -1;21944 -1;22570 -1;18290 -1;22254 -2;19215 -1;22829 -2;25656 -1;25813 -2;26139 -1;26688 -2;22095 -1;24778 -1;22731 -1;26622 -1;27494 -1;27754 -1;27808 -1;27926 -2;27860 -1;28023 -1;28071 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05054 R002.0777;16274 R002.0778;16930 R002.0779;17072 R002.0780;18494 R002.0781;18042 R002.0782;18494 R002.0783;21944 R002.0784;22570 R002.0785;18290 R002.0835;22254 R002.0787;19215 R002.0788;22829 R002.0789;25656 R002.0790;25813 R002.0791;26139 R002.0792;26688 R002.0793;22095 R002.0794;22254 R002.0795;24778 R002.0796;25813 R002.0797;22731 R002.0798;22829 R002.0799;26622 R002.0800;26688 R002.0801;27494 R002.0802;27754 R002.0803;27808 R002.0804;27926 R002.0805;27860 R002.0806;27926 R002.0807;28023 R002.0808;28071 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (782589) 33554432, degreeTerms% "05051 1;05054 -1;16274 -1;16930 -1;18042 -1;18494 -2;17072 -1;21944 -1;22570 -1;22095 -1;22254 -2;22731 -1;22829 -2;24778 -1;25813 -2;26622 -1;26688 -2;18290 -1;25656 -1;19215 -1;26139 -1;27494 -1;27754 -1;27860 -1;27926 -2;27808 -1;28023 -1;28071 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05054 R002.0777;16274 R002.0778;16930 R002.0779;17072 R002.0780;18494 R002.0781;18042 R002.0782;18494 R002.0783;21944 R002.0784;22570 R002.0785;18290 R002.0835;22254 R002.0787;19215 R002.0788;22829 R002.0789;25656 R002.0790;25813 R002.0791;26139 R002.0792;26688 R002.0793;22095 R002.0794;22254 R002.0795;24778 R002.0796;25813 R002.0797;22731 R002.0798;22829 R002.0799;26622 R002.0800;26688 R002.0801;27494 R002.0802;27754 R002.0803;27808 R002.0804;27926 R002.0805;27860 R002.0806;27926 R002.0807;28023 R002.0808;28071 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-261057) 33554432, degreeTerms% "05051 1;05053 -1;16873 -1;17072 -1;18042 -1;18494 -1;21814 -1;21944 -2;22570 -1;19036 -1;19215 -1;22731 -1;22829 -1;26084 -2;26139 -2;26622 -2;26688 -2;24639 -1;24778 -1;25656 -1;25813 -1;27777 -1;27808 -1;27860 -1;27926 -1;27962 -1;28023 -2;28071 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05053 R002.0777;16873 R002.0810;17072 R002.0780;18042 R002.0811;18494 R002.0781;21814 R002.0812;21944 R002.0784;21944 R002.0813;22570 R002.0785;19036 R002.0814;19215 R002.0788;22731 R002.0815;22829 R002.0789;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;24639 R002.0818;24778 R002.0796;25656 R002.0819;25813 R002.0797;26084 R002.0820;26622 R002.0800;26139 R002.0821;26688 R002.0801;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27962 R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-261057) 33554432, degreeTerms% "05051 1;05053 -1;16873 -1;18042 -1;17072 -1;18494 -1;21814 -1;21944 -2;22570 -1;24639 -1;25656 -1;24778 -1;25813 -1;26084 -2;26139 -2;26622 -2;26688 -2;19036 -1;22731 -1;19215 -1;22829 -1;27777 -1;27860 -1;27808 -1;27926 -1;27962 -1;28023 -2;28071 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05053 R002.0777;16873 R002.0810;17072 R002.0780;18042 R002.0811;18494 R002.0781;21814 R002.0812;21944 R002.0784;21944 R002.0813;22570 R002.0785;19036 R002.0814;19215 R002.0788;22731 R002.0815;22829 R002.0789;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;24639 R002.0818;24778 R002.0796;25656 R002.0819;25813 R002.0797;26084 R002.0820;26622 R002.0800;26139 R002.0821;26688 R002.0801;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27962 R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1170629) 33554432, degreeTerms% "05051 1;05052 -1;18069 -1;18290 -1;22095 -1;22254 -1;19036 -1;19215 -1;22731 -1;22829 -1;24639 -1;25656 -1;24778 -1;25813 -1;26084 -1;26139 -1;26622 -1;26688 -1;27460 -1;27494 -2;27754 -1;27777 -2;27808 -2;27860 -2;27926 -2;27962 -1;28023 -2;28071 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05052 R002.0777;18069 R002.0826;18290 R002.0835;22095 R002.0827;22254 R002.0787;19036 R002.0814;19215 R002.0788;22731 R002.0815;22829 R002.0789;24639 R002.0828;25656 R002.0790;24778 R002.0829;25813 R002.0791;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;27460 R002.0830;27494 R002.0802;27494 R002.0831;27754 R002.0803;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27777 R002.0832;27860 R002.0806;27808 R002.0833;27926 R002.0807;27962 R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1170629) 33554432, degreeTerms% "05051 1;05052 -1;18069 -1;22095 -1;18290 -1;22254 -1;24639 -1;24778 -1;25656 -1;25813 -1;19036 -1;22731 -1;19215 -1;22829 -1;26084 -1;26622 -1;26139 -1;26688 -1;27460 -1;27494 -2;27754 -1;27777 -2;27808 -2;27860 -2;27926 -2;27962 -1;28023 -2;28071 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05052 R002.0777;18069 R002.0826;18290 R002.0835;22095 R002.0827;22254 R002.0787;19036 R002.0814;19215 R002.0788;22731 R002.0815;22829 R002.0789;24639 R002.0828;25656 R002.0790;24778 R002.0829;25813 R002.0791;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;27460 R002.0830;27494 R002.0802;27494 R002.0831;27754 R002.0803;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27777 R002.0832;27860 R002.0806;27808 R002.0833;27926 R002.0807;27962 R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1363267) 67108864, degreeTerms% "01391 1;01405 -1;04112 -1;05642 -1;04356 -1;06757 -1;05626 -1;08435 -1;06749 -1;09293 -1;07234 -1;09977 -1;07769 -1;10617 -1;09969 -1;11060 -1;10609 -1;11463 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01405 P002.0708;04112 P002.0711;04356 R002.0845;05626 P002.0713;06749 P002.0714;05642 P002.0715;06757 R002.0846;08435 P002.0717;09293 P002.0718;07234 P002.0719;07769 P002.0720;09969 P002.0721;10609 P002.0722;09977 P002.0723;10617 P002.0724;11060 P002.0725;11463 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-577613) 8388608, degreeTerms% "01391 1;01393 -1;05060 -1;05642 -1;06323 -1;06757 -1;07467 -1;08435 -1;09137 -1;09293 -1;09777 -1;09977 -1;10336 -1;10617 -1;10969 -1;11060 -1;11238 -1;11463 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01393 P002.0708;05060 P002.0739;05642 P002.0715;06323 P002.0729;06757 R002.0846;07467 P002.0736;08435 P002.0717;09137 P002.0730;09293 P002.0718;09777 P002.0750;09977 P002.0723;10336 P002.0748;10617 P002.0724;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4037765) 67108864, degreeTerms% "01391 1;01400 -1;04241 -1;04356 -1;06323 -1;06757 -1;06307 -1;06749 -1;09137 -1;09293 -1;07582 -1;07769 -1;10336 -1;10617 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01400 P002.0708;04241 P002.0760;04356 R002.0845;06307 P002.0728;06749 P002.0714;06323 P002.0729;06757 R002.0846;09137 P002.0730;09293 P002.0718;07582 P002.0731;07769 P002.0720;10327 P002.0732;10609 P002.0722;10336 P002.0748;10617 P002.0724;11238 P002.0734;11463 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (600975) 16777216, degreeTerms% "01391 1;01396 -1;05034 -1;05626 -1;07467 -1;08435 -1;06307 -1;06749 -1;09137 -1;09293 -1;09771 -1;09969 -1;10969 -1;11060 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01396 P002.0708;05034 P002.0751;05626 P002.0713;06307 P002.0728;06749 P002.0714;07467 P002.0736;08435 P002.0717;09137 P002.0730;09293 P002.0718;09771 P002.0749;09969 P002.0721;10327 P002.0732;10609 P002.0722;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2884873) 33554432, degreeTerms% "01391 1;01392 -1;07025 -1;07234 -1;09777 -1;09977 -1;07582 -1;07769 -1;10336 -1;10617 -1;09771 -1;09969 -1;10969 -1;11060 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01392 P002.0708;07025 P002.0741;07234 P002.0719;07582 P002.0731;07769 P002.0720;09771 P002.0749;09969 P002.0721;10327 P002.0732;10609 P002.0722;09777 P002.0750;09977 P002.0723;10336 P002.0748;10617 P002.0724;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2468505) 67108864, degreeTerms% "05055 1;05061 -1;16275 -1;16931 -1;17071 -1;18496 -1;18043 -1;18508 -1;21945 -1;22573 -1;18291 -1;22252 -1;19214 -1;22827 -1;25658 -1;25816 -1;26138 -1;26689 -1;22102 -1;22263 -1;24777 -1;25831 -1;22746 -1;22838 -1;26650 -1;26716 -1;27493 -1;27755 -1;27807 -1;27927 -1;27866 -1;27932 -1;28024 -1;28072 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05061 R002.0834;16275 R002.0778;16931 R002.0779;17071 R002.0780;18496 R002.0781;18043 R002.0782;18508 R002.0783;21945 R002.0784;22573 R002.0785;18291 R002.0786;22252 R002.0787;19214 R002.0788;22827 R002.0789;25658 R002.0790;25816 R002.0791;26138 R002.0792;26689 R002.0793;22102 R002.0794;22263 R002.0795;24777 R002.0796;25831 R002.0797;22746 R002.0798;22838 R002.0799;26650 R002.0800;26716 R002.0801;27493 R002.0802;27755 R002.0803;27807 R002.0804;27927 R002.0805;27866 R002.0806;27932 R002.0807;28024 R002.0808;28072 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2472673) 33554432, degreeTerms% "05055 1;05060 -1;16280 -1;16931 -1;18050 -1;18496 -1;17078 -1;18508 -1;21952 -1;22573 -1;22094 -1;22252 -1;22729 -1;22827 -1;24796 -1;25816 -1;26623 -1;26689 -1;18295 -1;22263 -1;25662 -1;25831 -1;19222 -1;22838 -1;26159 -1;26716 -1;27508 -1;27755 -1;27861 -1;27927 -1;27812 -1;27932 -1;28029 -1;28072 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05060 R002.0834;16280 R002.0836;16931 R002.0779;18050 R002.0811;18496 R002.0781;17078 R002.0837;18508 R002.0783;21952 R002.0813;22573 R002.0785;22094 R002.0827;22252 R002.0787;22729 R002.0815;22827 R002.0789;24796 R002.0829;25816 R002.0791;26623 R002.0817;26689 R002.0793;18295 R002.0844;22263 R002.0795;25662 R002.0819;25831 R002.0797;19222 R002.0840;22838 R002.0799;26159 R002.0821;26716 R002.0801;27508 R002.0831;27755 R002.0803;27861 R002.0823;27927 R002.0805;27812 R002.0833;27932 R002.0807;28029 R002.0825;28072 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-903713) 33554432, degreeTerms% "05055 1;05059 -1;16869 -1;17071 -1;18050 -1;18496 -1;21815 -1;21945 -1;21952 -1;22573 -1;19035 -1;19214 -1;22729 -1;22827 -1;26083 -1;26138 -1;26623 -1;26689 -1;24638 -1;24777 -1;25662 -1;25831 -1;26104 -1;26650 -1;26159 -1;26716 -1;27776 -1;27807 -1;27861 -1;27927 -1;27963 -1;28024 -1;28029 -1;28072 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05059 R002.0834;16869 R002.0851;17071 R002.0780;18050 R002.0811;18496 R002.0781;21815 R002.0812;21945 R002.0784;21952 R002.0813;22573 R002.0785;19035 R002.0814;19214 R002.0788;22729 R002.0815;22827 R002.0789;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;24638 R002.0818;24777 R002.0796;25662 R002.0819;25831 R002.0797;26104 R002.0820;26650 R002.0800;26159 R002.0821;26716 R002.0801;27776 R002.0822;27807 R002.0804;27861 R002.0823;27927 R002.0805;27963 R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-9272793) 67108864, degreeTerms% "05055 1;05058 -1;16870 -1;18043 -1;17078 -1;18508 -1;21815 -1;21945 -1;21952 -1;22573 -1;24643 -1;25658 -1;24796 -1;25816 -1;26083 -1;26138 -1;26623 -1;26689 -1;19048 -1;22746 -1;19222 -1;22838 -1;26104 -1;26650 -1;26159 -1;26716 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;28024 -1;28029 -1;28072 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05058 R002.0834;16870 R002.0847;18043 R002.0782;17078 R002.0837;18508 R002.0783;21815 R002.0812;21945 R002.0784;21952 R002.0813;22573 R002.0785;24643 R002.0848;25658 R002.0790;24796 R002.0829;25816 R002.0791;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;19048 R002.0842;22746 R002.0798;19222 R002.0840;22838 R002.0799;26104 R002.0820;26650 R002.0800;26159 R002.0821;26716 R002.0801;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-19988265) 67108864, degreeTerms% "05055 1;05057 -1;18072 -1;18291 -1;22094 -1;22252 -1;19035 -1;19214 -1;22729 -1;22827 -1;24643 -1;25658 -1;24796 -1;25816 -1;26083 -1;26138 -1;26623 -1;26689 -1;27459 -1;27493 -1;27508 -1;27755 -1;27776 -1;27807 -1;27861 -1;27927 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;28024 -1;28029 -1;28072 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05057 R002.0834;18072 R002.0826;18291 R002.0786;22094 R002.0827;22252 R002.0787;19035 R002.0814;19214 R002.0788;22729 R002.0815;22827 R002.0789;24643 R002.0848;25658 R002.0790;24796 R002.0829;25816 R002.0791;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;27459 R002.0830;27493 R002.0802;27508 R002.0831;27755 R002.0803;27776 R002.0822;27807 R002.0804;27861 R002.0823;27927 R002.0805;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1149883) 67108864, degreeTerms% "05055 1;05056 -1;18076 -1;22102 -1;18295 -1;22263 -1;24638 -1;24777 -1;25662 -1;25831 -1;19048 -1;22746 -1;19222 -1;22838 -1;26104 -1;26650 -1;26159 -1;26716 -1;27459 -1;27493 -1;27508 -1;27755 -1;27776 -1;27807 -1;27861 -1;27927 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;28024 -1;28029 -1;28072 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05056 R002.0834;18076 R002.0843;22102 R002.0794;18295 R002.0844;22263 R002.0795;24638 R002.0818;24777 R002.0796;25662 R002.0819;25831 R002.0797;19048 R002.0842;22746 R002.0798;19222 R002.0840;22838 R002.0799;26104 R002.0820;26650 R002.0800;26159 R002.0821;26716 R002.0801;27459 R002.0830;27493 R002.0802;27508 R002.0831;27755 R002.0803;27776 R002.0822;27807 R002.0804;27861 R002.0823;27927 R002.0805;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1625609) 67108864, degreeTerms% "00480 1;00481 -1;01426 -1;02784 -1;01702 -1;03227 -2;02633 -1;03100 -1;03609 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00481 P002.0762;01426 P002.0710;01702 P002.0763;02633 P002.0698;03100 P002.0699;02784 P002.0706;03227 P002.0761;03227 P002.0766;03609 P002.0703"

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

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1625609) 67108864, degreeTerms% "00480 1;00481 -1;01426 -1;02784 -1;02633 -1;03227 -2;01702 -1;03100 -1;03609 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00481 P002.0762;01426 P002.0710;01702 P002.0763;02633 P002.0698;03100 P002.0699;02784 P002.0706;03227 P002.0761;03227 P002.0766;03609 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1070507) 67108864, degreeTerms% "00480 1;00483 -1;01284 -1;01702 -1;02633 -1;03227 -1;02558 -1;03100 -2;03609 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00483 P002.0762;01284 P002.0708;01702 P002.0763;02558 P002.0697;03100 P002.0699;02633 P002.0705;03227 P002.0761;03100 P002.0701;03609 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1070507) 67108864, degreeTerms% "00480 1;00483 -1;01284 -1;02633 -1;01702 -1;03227 -1;02558 -1;03100 -2;03609 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00483 P002.0762;01284 P002.0708;01702 P002.0763;02558 P002.0697;03100 P002.0699;02633 P002.0705;03227 P002.0761;03100 P002.0701;03609 P002.0703"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (102383) 67108864, degreeTerms% "01412 1;01414 -1;05065 -1;05684 -1;07443 -1;08469 -1;06386 -1;06796 -1;09156 -1;09347 -1;09795 -1;10047 -1;10960 -1;11067 -1;10402 -1;10722 -1;11245 -1;11470 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01414 P002.0708;05065 P002.0739;05684 P002.0715;06386 P002.0729;06796 R002.0846;07443 P002.0736;08469 P002.0717;09156 P002.0730;09347 P002.0718;09795 P002.0750;10047 P002.0723;10402 P002.0748;10722 P002.0724;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (569655) 67108864, degreeTerms% "01412 1;01426 -1;04118 -1;05684 -1;05647 -1;08469 -1;04362 -1;06796 -1;06768 -1;09347 -1;07276 -1;10047 -1;10032 -1;11067 -1;07842 -1;10722 -1;10707 -1;11470 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01426 P002.0708;04118 P002.0711;04362 R002.0845;05647 P002.0713;06768 P002.0714;05684 P002.0715;06796 R002.0846;08469 P002.0717;09347 P002.0718;07276 P002.0719;07842 P002.0720;10032 P002.0721;10707 P002.0722;10047 P002.0723;10722 P002.0724;11067 P002.0725;11470 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (571805) 33554432, degreeTerms% "01412 1;01417 -1;05016 -1;07443 -1;05647 -1;08469 -1;06335 -1;09156 -1;06768 -1;09347 -1;09762 -1;10960 -1;10032 -1;11067 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01417 P002.0708;05016 P002.0751;05647 P002.0713;06335 P002.0728;06768 P002.0714;07443 P002.0736;08469 P002.0717;09156 P002.0730;09347 P002.0718;09762 P002.0737;10032 P002.0721;10374 P002.0732;10707 P002.0722;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1884035) 33554432, degreeTerms% "01412 1;01421 -1;04212 -1;06386 -1;04362 -1;06796 -1;06335 -1;09156 -1;06768 -1;09347 -1;07595 -1;10402 -1;07842 -1;10722 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01421 P002.0708;04212 P002.0760;04362 R002.0845;06335 P002.0728;06768 P002.0714;06386 P002.0729;06796 R002.0846;09156 P002.0730;09347 P002.0718;07595 P002.0764;07842 P002.0720;10374 P002.0732;10707 P002.0722;10402 P002.0748;10722 P002.0724;11245 P002.0734;11470 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4713387) 67108864, degreeTerms% "01412 1;01413 -1;07072 -1;09795 -1;07276 -1;10047 -1;09762 -1;10960 -1;10032 -1;11067 -1;07595 -1;10402 -1;07842 -1;10722 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01413 P002.0708;07072 P002.0741;07276 P002.0719;07595 P002.0764;07842 P002.0720;09762 P002.0737;10032 P002.0721;10374 P002.0732;10707 P002.0722;09795 P002.0750;10047 P002.0723;10402 P002.0748;10722 P002.0724;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1206063) 16777216, degreeTerms% "05062 1;05065 -1;16281 -1;16932 -1;17076 -1;18511 -2;18052 -1;21954 -1;22577 -1;18296 -1;22261 -2;19221 -1;22836 -2;25666 -1;25837 -2;26158 -1;26717 -2;22101 -1;24795 -1;22744 -1;26651 -1;27507 -1;27756 -1;27811 -1;27933 -2;27867 -1;28030 -1;28073 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05065 R002.0777;16281 R002.0778;16932 R002.0779;17076 R002.0780;18511 R002.0781;18052 R002.0782;18511 R002.0783;21954 R002.0784;22577 R002.0785;18296 R002.0786;22261 R002.0787;19221 R002.0788;22836 R002.0789;25666 R002.0790;25837 R002.0791;26158 R002.0792;26717 R002.0793;22101 R002.0794;22261 R002.0795;24795 R002.0796;25837 R002.0797;22744 R002.0798;22836 R002.0799;26651 R002.0800;26717 R002.0801;27507 R002.0802;27756 R002.0803;27811 R002.0804;27933 R002.0805;27867 R002.0806;27933 R002.0807;28030 R002.0808;28073 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1206063) 16777216, degreeTerms% "05062 1;05065 -1;16281 -1;16932 -1;18052 -1;18511 -2;17076 -1;21954 -1;22577 -1;22101 -1;22261 -2;22744 -1;22836 -2;24795 -1;25837 -2;26651 -1;26717 -2;18296 -1;25666 -1;19221 -1;26158 -1;27507 -1;27756 -1;27867 -1;27933 -2;27811 -1;28030 -1;28073 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05065 R002.0777;16281 R002.0778;16932 R002.0779;17076 R002.0780;18511 R002.0781;18052 R002.0782;18511 R002.0783;21954 R002.0784;22577 R002.0785;18296 R002.0786;22261 R002.0787;19221 R002.0788;22836 R002.0789;25666 R002.0790;25837 R002.0791;26158 R002.0792;26717 R002.0793;22101 R002.0794;22261 R002.0795;24795 R002.0796;25837 R002.0797;22744 R002.0798;22836 R002.0799;26651 R002.0800;26717 R002.0801;27507 R002.0802;27756 R002.0803;27811 R002.0804;27933 R002.0805;27867 R002.0806;27933 R002.0807;28030 R002.0808;28073 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-63671) 16777216, degreeTerms% "05062 1;05064 -1;16866 -1;17076 -1;18052 -1;18511 -1;21818 -1;21954 -2;22577 -1;19047 -1;19221 -1;22744 -1;22836 -1;26103 -2;26158 -2;26651 -2;26717 -2;24641 -1;24795 -1;25666 -1;25837 -1;27780 -1;27811 -1;27867 -1;27933 -1;27964 -1;28030 -2;28073 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05064 R002.0777;16866 R002.0851;17076 R002.0780;18052 R002.0811;18511 R002.0781;21818 R002.0812;21954 R002.0784;21954 R002.0813;22577 R002.0785;19047 R002.0814;19221 R002.0788;22744 R002.0815;22836 R002.0789;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;24641 R002.0852;24795 R002.0796;25666 R002.0819;25837 R002.0797;26103 R002.0820;26651 R002.0800;26158 R002.0821;26717 R002.0801;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27964 R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-63671) 16777216, degreeTerms% "05062 1;05064 -1;16866 -1;18052 -1;17076 -1;18511 -1;21818 -1;21954 -2;22577 -1;24641 -1;25666 -1;24795 -1;25837 -1;26103 -2;26158 -2;26651 -2;26717 -2;19047 -1;22744 -1;19221 -1;22836 -1;27780 -1;27867 -1;27811 -1;27933 -1;27964 -1;28030 -2;28073 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05064 R002.0777;16866 R002.0851;17076 R002.0780;18052 R002.0811;18511 R002.0781;21818 R002.0812;21954 R002.0784;21954 R002.0813;22577 R002.0785;19047 R002.0814;19221 R002.0788;22744 R002.0815;22836 R002.0789;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;24641 R002.0852;24795 R002.0796;25666 R002.0819;25837 R002.0797;26103 R002.0820;26651 R002.0800;26158 R002.0821;26717 R002.0801;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27964 R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-123247) 67108864, degreeTerms% "05062 1;05063 -1;18082 -1;18296 -1;22101 -1;22261 -1;19047 -1;19221 -1;22744 -1;22836 -1;24641 -1;25666 -1;24795 -1;25837 -1;26103 -1;26158 -1;26651 -1;26717 -1;27464 -1;27507 -2;27756 -1;27780 -2;27811 -2;27867 -2;27933 -2;27964 -1;28030 -2;28073 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05063 R002.0777;18082 R002.0826;18296 R002.0786;22101 R002.0827;22261 R002.0787;19047 R002.0814;19221 R002.0788;22744 R002.0815;22836 R002.0789;24641 R002.0848;25666 R002.0790;24795 R002.0829;25837 R002.0791;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;27464 R002.0830;27507 R002.0802;27507 R002.0831;27756 R002.0803;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27780 R002.0832;27867 R002.0806;27811 R002.0833;27933 R002.0807;27964 R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-123247) 67108864, degreeTerms% "05062 1;05063 -1;18082 -1;22101 -1;18296 -1;22261 -1;24641 -1;24795 -1;25666 -1;25837 -1;19047 -1;22744 -1;19221 -1;22836 -1;26103 -1;26651 -1;26158 -1;26717 -1;27464 -1;27507 -2;27756 -1;27780 -2;27811 -2;27867 -2;27933 -2;27964 -1;28030 -2;28073 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05063 R002.0777;18082 R002.0826;18296 R002.0786;22101 R002.0827;22261 R002.0787;19047 R002.0814;19221 R002.0788;22744 R002.0815;22836 R002.0789;24641 R002.0848;25666 R002.0790;24795 R002.0829;25837 R002.0791;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;27464 R002.0830;27507 R002.0802;27507 R002.0831;27756 R002.0803;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27780 R002.0832;27867 R002.0806;27811 R002.0833;27933 R002.0807;27964 R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;00087 -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00087 P001.0603;00295 P001.0481;00537 P001.0478;00598 P001.0482;00690 P001.0480"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;00087 -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2672775) 33554432, degreeTerms% "00084 1;00085 -1;00456 -1;00598 -2;00690 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00085 P001.0443;00456 P001.0483;00598 P001.0482;00598 P001.0479;00690 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-102553) 16777216, degreeTerms% "00280 1;00286 -1;01115 -1;02561 -1;01454 -1;02797 -1;02039 -1;03096 -1;02284 -1;03342 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00286 P001.0481;01115 P001.0572;01454 P001.0524;02039 P001.0532;02284 P001.0526;02561 P001.0573;02797 P001.0528;03096 P001.0534;03342 P001.0530"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (220083) 67108864, degreeTerms% "00280 1;00281 -1;01972 -1;02561 -1;02429 -1;02797 -1;02721 -1;03096 -1;02928 -1;03342 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00281 P001.0481;01972 P001.0537;02429 P003.0965;02561 P001.0573;02797 P001.0528;02721 P001.0536;02928 P001.0529;03096 P001.0534;03342 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04848
end
