module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import ENReplay.Keys.P014
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P033
public import ENReplay.Keys.P036
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059

@[expose] public section

/- ENReplay.Batches.Degree.B0136 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1294837) 67108864, degreeTerms% "07343 1;07349 -1;16844 -1;17505 -1;19930 -1;20328 -1;19934 -1;20341 -1;23598 -1;23890 -1;24611 -1;25282 -1;27698 -1;28859 -1;27712 -1;28886 -1;32489 -1;33042 -1;24612 -1;25283 -1;27699 -1;28860 -1;27713 -1;28887 -1;32490 -1;33043 -1;34709 -1;34846 -1;35109 -1;35419 -1;35115 -1;35426 -1;35556 -1;35627 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07349 B08640.65;16844 B08640.66;17505 B08640.67;19930 B08640.132;20328 B08640.69;19934 B08640.70;20341 B08640.71;23598 B08640.72;23890 B08640.73;24611 B08640.74;25282 B08640.75;27698 B08640.133;28859 B08640.77;27712 B08640.78;28886 B08640.79;32489 B08640.80;33042 B08640.81;24612 B08640.82;25283 B08640.83;27699 B08640.134;28860 B08640.85;27713 B08640.86;28887 B08640.87;32490 B08640.88;33043 B08640.89;34709 B08640.130;34846 B08640.91;35109 B08640.92;35419 B08640.93;35115 B08640.94;35426 B08640.95;35556 B08640.96;35627 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-145429) 16777216, degreeTerms% "07343 1;07348 -1;17305 -1;17505 -1;20178 -1;20328 -1;20184 -1;20341 -1;23814 -1;23890 -1;25205 -1;25282 -1;28604 -1;28859 -1;28621 -1;28886 -1;32915 -1;33042 -1;25207 -1;25283 -1;28605 -1;28860 -1;28622 -1;28887 -1;32916 -1;33043 -1;34810 -1;34846 -1;35358 -1;35419 -1;35365 -1;35426 -1;35594 -1;35627 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07348 B08640.65;17305 B08640.98;17505 B08640.67;20178 B08640.99;20328 B08640.69;20184 B08640.100;20341 B08640.71;23814 B08640.101;23890 B08640.73;25205 B08640.102;25282 B08640.75;28604 B08640.103;28859 B08640.77;28621 B08640.104;28886 B08640.79;32915 B08640.105;33042 B08640.81;25207 B08640.106;25283 B08640.83;28605 B08640.107;28860 B08640.85;28622 B08640.108;28887 B08640.87;32916 B08640.109;33043 B08640.89;34810 B08640.110;34846 B08640.91;35358 B08640.111;35419 B08640.93;35365 B08640.112;35426 B08640.95;35594 B08640.113;35627 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-305721) 33554432, degreeTerms% "07343 1;07347 -1;19410 -1;19930 -1;20178 -1;20328 -1;23556 -1;23598 -1;23814 -1;23890 -1;27562 -1;27698 -1;28604 -1;28859 -1;32383 -1;32489 -1;32915 -1;33042 -1;27563 -1;27699 -1;28605 -1;28860 -1;32384 -1;32490 -1;32916 -1;33043 -1;35058 -1;35109 -1;35358 -1;35419 -1;35511 -1;35556 -1;35594 -1;35627 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07347 B08640.65;19410 B08640.115;19930 B08640.132;20178 B08640.99;20328 B08640.69;23556 B08640.116;23598 B08640.72;23814 B08640.101;23890 B08640.73;27562 B08640.117;27698 B08640.133;28604 B08640.103;28859 B08640.77;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;27563 B08640.119;27699 B08640.134;28605 B08640.107;28860 B08640.85;32384 B08640.120;32490 B08640.88;32916 B08640.109;33043 B08640.89;35058 B08640.121;35109 B08640.92;35358 B08640.111;35419 B08640.93;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1119553) 67108864, degreeTerms% "07343 1;07346 -1;19432 -1;19934 -1;20184 -1;20341 -1;23556 -1;23598 -1;23814 -1;23890 -1;27592 -1;27712 -1;28621 -1;28886 -1;32383 -1;32489 -1;32915 -1;33042 -1;27593 -1;27713 -1;28622 -1;28887 -1;32384 -1;32490 -1;32916 -1;33043 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35556 -1;35594 -1;35627 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07346 B08640.65;19432 B08640.128;19934 B08640.70;20184 B08640.100;20341 B08640.71;23556 B08640.116;23598 B08640.72;23814 B08640.101;23890 B08640.73;27592 B08640.125;27712 B08640.78;28621 B08640.104;28886 B08640.79;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;27593 B08640.129;27713 B08640.86;28622 B08640.108;28887 B08640.87;32384 B08640.120;32490 B08640.88;32916 B08640.109;33043 B08640.89;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 B08640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1203593) 67108864, degreeTerms% "07343 1;07345 -1;24186 -1;24611 -1;25205 -1;25282 -1;27562 -1;27698 -1;28604 -1;28859 -1;27592 -1;27712 -1;28621 -1;28886 -1;32383 -1;32489 -1;32915 -1;33042 -1;32537 -1;34709 -1;34810 -1;34846 -1;35058 -1;35109 -1;35358 -1;35419 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35556 -1;35594 -1;35627 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07345 B08640.65;24186 B08640.124;24611 B08640.74;25205 B08640.102;25282 B08640.75;27562 B08640.117;27698 B08640.133;28604 B08640.103;28859 B08640.77;27592 B08640.125;27712 B08640.78;28621 B08640.104;28886 B08640.79;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;32537 B08640.126;34709 B08640.130;34810 B08640.110;34846 B08640.91;35058 B08640.121;35109 B08640.92;35358 B08640.111;35419 B08640.93;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 B08640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-685541) 16777216, degreeTerms% "07343 1;07344 -1;24204 -1;24612 -1;25207 -1;25283 -1;27563 -1;27699 -1;28605 -1;28860 -1;27593 -1;27713 -1;28622 -1;28887 -1;32384 -1;32490 -1;32916 -1;33043 -1;32537 -1;34709 -1;34810 -1;34846 -1;35058 -1;35109 -1;35358 -1;35419 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35556 -1;35594 -1;35627 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07344 B08640.65;24204 B08640.131;24612 B08640.82;25207 B08640.106;25283 B08640.83;27563 B08640.119;27699 B08640.134;28605 B08640.107;28860 B08640.85;27593 B08640.129;27713 B08640.86;28622 B08640.108;28887 B08640.87;32384 B08640.120;32490 B08640.88;32916 B08640.109;33043 B08640.89;32537 B08640.126;34709 B08640.130;34810 B08640.110;34846 B08640.91;35058 B08640.121;35109 B08640.92;35358 B08640.111;35419 B08640.93;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 B08640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-321953) 33554432, degreeTerms% "07350 1;07355 -1;16845 -1;17506 -1;19929 -1;20330 -1;19935 -1;20343 -1;23599 -1;23893 -1;24613 -2;25284 -2;27697 -2;28862 -2;27715 -2;28889 -2;32494 -2;33047 -2;34710 -1;34847 -1;35110 -1;35420 -1;35116 -1;35427 -1;35557 -1;35628 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07355 B08640.65;16845 B08640.66;17506 B08640.67;19929 B08640.132;20330 B08640.69;19935 B08640.70;20343 B08640.71;23599 B08640.72;23893 B08640.73;24613 B08640.74;25284 B08640.75;27697 B08640.133;28862 B08640.77;27715 B08640.78;28889 B08640.79;32494 B08640.80;33047 B08640.81;24613 B08640.82;25284 B08640.83;27697 B08640.134;28862 B08640.85;27715 B08640.86;28889 B08640.87;32494 B08640.88;33047 B08640.89;34710 B08640.130;34847 B08640.91;35110 B08640.92;35420 B08640.93;35116 B08640.94;35427 B08640.95;35557 B08640.96;35628 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-875651) 67108864, degreeTerms% "07350 1;07354 -1;17316 -1;17506 -1;20180 -1;20330 -1;20186 -1;20343 -1;23817 -1;23893 -1;25208 -2;25284 -2;28607 -2;28862 -2;28624 -2;28889 -2;32920 -2;33047 -2;34812 -1;34847 -1;35359 -1;35420 -1;35366 -1;35427 -1;35595 -1;35628 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07354 B08640.65;17316 B08640.98;17506 B08640.67;20180 B08640.99;20330 B08640.69;20186 B08640.100;20343 B08640.71;23817 B08640.101;23893 B08640.73;25208 B08640.102;25284 B08640.75;28607 B08640.103;28862 B08640.77;28624 B08640.104;28889 B08640.79;32920 B08640.105;33047 B08640.81;25208 B08640.106;25284 B08640.83;28607 B08640.107;28862 B08640.85;28624 B08640.108;28889 B08640.87;32920 B08640.109;33047 B08640.89;34812 B08640.110;34847 B08640.91;35359 B08640.111;35420 B08640.93;35366 B08640.112;35427 B08640.95;35595 B08640.113;35628 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-115937) 16777216, degreeTerms% "07350 1;07353 -1;19405 -1;19929 -1;20180 -1;20330 -1;23557 -1;23599 -1;23817 -1;23893 -1;27561 -2;27697 -2;28607 -2;28862 -2;32388 -2;32494 -2;32920 -2;33047 -2;35059 -1;35110 -1;35359 -1;35420 -1;35512 -1;35557 -1;35595 -1;35628 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07353 B08640.65;19405 B08640.115;19929 B08640.132;20180 B08640.99;20330 B08640.69;23557 B08640.116;23599 B08640.72;23817 B08640.101;23893 B08640.73;27561 B08640.117;27697 B08640.133;28607 B08640.103;28862 B08640.77;32388 B08640.118;32494 B08640.80;32920 B08640.105;33047 B08640.81;27561 B08640.119;27697 B08640.134;28607 B08640.107;28862 B08640.85;32388 B08640.120;32494 B08640.88;32920 B08640.109;33047 B08640.89;35059 B08640.121;35110 B08640.92;35359 B08640.111;35420 B08640.93;35512 B08640.122;35557 B08640.96;35595 B08640.113;35628 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1227049) 67108864, degreeTerms% "07350 1;07352 -1;19415 -1;19935 -1;20186 -1;20343 -1;23557 -1;23599 -1;23817 -1;23893 -1;27591 -2;27715 -2;28624 -2;28889 -2;32388 -2;32494 -2;32920 -2;33047 -2;35065 -1;35116 -1;35366 -1;35427 -1;35512 -1;35557 -1;35595 -1;35628 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07352 B08640.65;19415 B08640.128;19935 B08640.70;20186 B08640.100;20343 B08640.71;23557 B08640.116;23599 B08640.72;23817 B08640.101;23893 B08640.73;27591 B08640.125;27715 B08640.78;28624 B08640.104;28889 B08640.79;32388 B08640.118;32494 B08640.80;32920 B08640.105;33047 B08640.81;27591 B08640.129;27715 B08640.86;28624 B08640.108;28889 B08640.87;32388 B08640.120;32494 B08640.88;32920 B08640.109;33047 B08640.89;35065 B08640.127;35116 B08640.94;35366 B08640.112;35427 B08640.95;35512 B08640.122;35557 B08640.96;35595 B08640.113;35628 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-486395) 67108864, degreeTerms% "07350 1;07351 -1;24205 -1;24613 -1;25208 -1;25284 -1;27561 -1;27697 -1;28607 -1;28862 -1;27591 -1;27715 -1;28624 -1;28889 -1;32388 -1;32494 -1;32920 -1;33047 -1;32548 -1;34710 -1;34812 -1;34847 -1;35059 -1;35110 -1;35359 -1;35420 -1;35065 -1;35116 -1;35366 -1;35427 -1;35512 -1;35557 -1;35595 -1;35628 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07351 B08640.123;24205 B08640.124;24613 B08640.74;25208 B08640.102;25284 B08640.75;27561 B08640.117;27697 B08640.133;28607 B08640.103;28862 B08640.77;27591 B08640.125;27715 B08640.78;28624 B08640.104;28889 B08640.79;32388 B08640.118;32494 B08640.80;32920 B08640.105;33047 B08640.81;32548 B08640.126;34710 B08640.130;34812 B08640.110;34847 B08640.91;35059 B08640.121;35110 B08640.92;35359 B08640.111;35420 B08640.93;35065 B08640.127;35116 B08640.94;35366 B08640.112;35427 B08640.95;35512 B08640.122;35557 B08640.96;35595 B08640.113;35628 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-486395) 67108864, degreeTerms% "07350 1;07351 -1;24205 -1;24613 -1;25208 -1;25284 -1;27561 -1;27697 -1;28607 -1;28862 -1;27591 -1;27715 -1;28624 -1;28889 -1;32388 -1;32494 -1;32920 -1;33047 -1;32548 -1;34710 -1;34812 -1;34847 -1;35059 -1;35110 -1;35359 -1;35420 -1;35065 -1;35116 -1;35366 -1;35427 -1;35512 -1;35557 -1;35595 -1;35628 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-325517) 67108864, degreeTerms% "07356 1;07361 -1;16846 -1;17507 -1;19931 -2;20344 -2;23601 -1;23894 -1;24599 -1;25286 -1;27701 -2;28874 -2;32495 -1;33048 -1;24614 -1;25294 -1;27710 -2;28891 -2;32502 -1;33056 -1;34700 -1;34848 -1;35117 -2;35428 -2;35558 -1;35629 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07361 B08640.65;16846 B08640.66;17507 B08640.67;19931 B08640.132;20344 B08640.69;19931 B08640.135;20344 B08640.71;23601 B08640.72;23894 B08640.73;24599 B08640.138;25286 B08640.75;27701 B08640.133;28874 B08640.77;27701 B08640.136;28874 B08640.79;32495 B08640.80;33048 B08640.81;24614 B08640.139;25294 B08640.83;27710 B08640.134;28891 B08640.85;27710 B08640.137;28891 B08640.87;32502 B08640.88;33056 B08640.89;34700 B08640.130;34848 B08640.91;35117 B08640.92;35428 B08640.93;35117 B08640.94;35428 B08640.95;35558 B08640.96;35629 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-814459) 67108864, degreeTerms% "07356 1;07360 -1;17317 -1;17507 -1;20187 -2;20344 -2;23818 -1;23894 -1;25210 -1;25286 -1;28609 -2;28874 -2;32921 -1;33048 -1;25217 -1;25294 -1;28626 -2;28891 -2;32929 -1;33056 -1;34813 -1;34848 -1;35367 -2;35428 -2;35596 -1;35629 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07360 B08640.65;17317 B08640.98;17507 B08640.67;20187 B08640.99;20344 B08640.69;20187 B08640.100;20344 B08640.71;23818 B08640.101;23894 B08640.73;25210 B08640.102;25286 B08640.75;28609 B08640.103;28874 B08640.77;28609 B08640.104;28874 B08640.79;32921 B08640.105;33048 B08640.81;25217 B08640.106;25294 B08640.83;28626 B08640.107;28891 B08640.85;28626 B08640.108;28891 B08640.87;32929 B08640.109;33056 B08640.89;34813 B08640.110;34848 B08640.91;35367 B08640.111;35428 B08640.93;35367 B08640.112;35428 B08640.95;35596 B08640.113;35629 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4135) 524288, degreeTerms% "07356 1;07359 -1;19426 -1;19931 -1;20187 -1;20344 -1;23560 -1;23601 -1;23818 -1;23894 -1;27574 -1;27701 -1;28609 -1;28874 -1;32389 -1;32495 -1;32921 -1;33048 -1;27582 -1;27710 -1;28626 -1;28891 -1;32396 -1;32502 -1;32929 -1;33056 -1;35066 -1;35117 -1;35367 -1;35428 -1;35513 -1;35558 -1;35596 -1;35629 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07359 B08640.114;19426 B08640.115;19931 B08640.132;20187 B08640.99;20344 B08640.69;23560 B08640.116;23601 B08640.72;23818 B08640.101;23894 B08640.73;27574 B08640.117;27701 B08640.133;28609 B08640.103;28874 B08640.77;32389 B08640.118;32495 B08640.80;32921 B08640.105;33048 B08640.81;27582 B08640.119;27710 B08640.134;28626 B08640.107;28891 B08640.85;32396 B08640.120;32502 B08640.88;32929 B08640.109;33056 B08640.89;35066 B08640.121;35117 B08640.92;35367 B08640.111;35428 B08640.93;35513 B08640.122;35558 B08640.96;35596 B08640.113;35629 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4135) 524288, degreeTerms% "07356 1;07359 -1;19426 -1;19931 -1;20187 -1;20344 -1;23560 -1;23601 -1;23818 -1;23894 -1;27574 -1;27701 -1;28609 -1;28874 -1;32389 -1;32495 -1;32921 -1;33048 -1;27582 -1;27710 -1;28626 -1;28891 -1;32396 -1;32502 -1;32929 -1;33056 -1;35066 -1;35117 -1;35367 -1;35428 -1;35513 -1;35558 -1;35596 -1;35629 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows08704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1247317) 67108864, degreeTerms% "07356 1;07358 -1;24175 -1;24599 -1;25210 -1;25286 -1;27574 -2;27701 -2;28609 -2;28874 -2;32389 -1;32495 -1;32921 -1;33048 -1;32524 -1;34700 -1;34813 -1;34848 -1;35066 -2;35117 -2;35367 -2;35428 -2;35513 -1;35558 -1;35596 -1;35629 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07358 B08640.65;24175 B08640.124;24599 B08640.138;25210 B08640.102;25286 B08640.75;27574 B08640.117;27701 B08640.133;28609 B08640.103;28874 B08640.77;27574 B08640.125;27701 B08640.136;28609 B08640.104;28874 B08640.79;32389 B08640.118;32495 B08640.80;32921 B08640.105;33048 B08640.81;32524 B08640.126;34700 B08640.130;34813 B08640.110;34848 B08640.91;35066 B08640.121;35117 B08640.92;35367 B08640.111;35428 B08640.93;35066 B08640.127;35117 B08640.94;35367 B08640.112;35428 B08640.95;35513 B08640.122;35558 B08640.96;35596 B08640.113;35629 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1147283) 67108864, degreeTerms% "07356 1;07357 -1;24206 -1;24614 -1;25217 -1;25294 -1;27582 -2;27710 -2;28626 -2;28891 -2;32396 -1;32502 -1;32929 -1;33056 -1;32524 -1;34700 -1;34813 -1;34848 -1;35066 -2;35117 -2;35367 -2;35428 -2;35513 -1;35558 -1;35596 -1;35629 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07357 B08640.65;24206 B08640.131;24614 B08640.139;25217 B08640.106;25294 B08640.83;27582 B08640.119;27710 B08640.134;28626 B08640.107;28891 B08640.85;27582 B08640.129;27710 B08640.137;28626 B08640.108;28891 B08640.87;32396 B08640.120;32502 B08640.88;32929 B08640.109;33056 B08640.89;32524 B08640.126;34700 B08640.130;34813 B08640.110;34848 B08640.91;35066 B08640.121;35117 B08640.92;35367 B08640.111;35428 B08640.93;35066 B08640.127;35117 B08640.94;35367 B08640.112;35428 B08640.95;35513 B08640.122;35558 B08640.96;35596 B08640.113;35629 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-58943) 33554432, degreeTerms% "07362 1;07366 -1;16847 -1;17508 -1;19932 -2;20345 -2;23602 -1;23895 -1;24602 -2;25288 -2;27703 -4;28876 -4;32496 -2;33049 -2;34701 -1;34849 -1;35118 -2;35429 -2;35559 -1;35630 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07366 B08640.65;16847 B08640.66;17508 B08640.67;19932 B08640.132;20345 B08640.69;19932 B08640.135;20345 B08640.71;23602 B08640.72;23895 B08640.73;24602 B08640.138;25288 B08640.75;27703 B08640.133;28876 B08640.77;27703 B08640.136;28876 B08640.79;32496 B08640.80;33049 B08640.81;24602 B08640.139;25288 B08640.83;27703 B08640.134;28876 B08640.85;27703 B08640.137;28876 B08640.87;32496 B08640.88;33049 B08640.89;34701 B08640.130;34849 B08640.91;35118 B08640.92;35429 B08640.93;35118 B08640.94;35429 B08640.95;35559 B08640.96;35630 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-24795) 4194304, degreeTerms% "07362 1;07365 -1;17318 -1;17508 -1;20188 -2;20345 -2;23819 -1;23895 -1;25211 -2;25288 -2;28611 -4;28876 -4;32922 -2;33049 -2;34814 -1;34849 -1;35368 -2;35429 -2;35597 -1;35630 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07365 B08640.65;17318 B08640.98;17508 B08640.67;20188 B08640.99;20345 B08640.69;20188 B08640.100;20345 B08640.71;23819 B08640.101;23895 B08640.73;25211 B08640.102;25288 B08640.75;28611 B08640.103;28876 B08640.77;28611 B08640.104;28876 B08640.79;32922 B08640.105;33049 B08640.81;25211 B08640.106;25288 B08640.83;28611 B08640.107;28876 B08640.85;28611 B08640.108;28876 B08640.87;32922 B08640.109;33049 B08640.89;34814 B08640.110;34849 B08640.91;35368 B08640.111;35429 B08640.93;35368 B08640.112;35429 B08640.95;35597 B08640.113;35630 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-175411) 67108864, degreeTerms% "07362 1;07364 -1;19427 -1;19932 -1;20188 -1;20345 -1;23561 -1;23602 -1;23819 -1;23895 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -2;32496 -2;32922 -2;33049 -2;35067 -1;35118 -1;35368 -1;35429 -1;35514 -1;35559 -1;35597 -1;35630 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07364 B08640.114;19427 B08640.115;19932 B08640.132;20188 B08640.99;20345 B08640.69;23561 B08640.116;23602 B08640.72;23819 B08640.101;23895 B08640.73;27575 B08640.117;27703 B08640.133;28611 B08640.103;28876 B08640.77;32390 B08640.118;32496 B08640.80;32922 B08640.105;33049 B08640.81;27575 B08640.119;27703 B08640.134;28611 B08640.107;28876 B08640.85;32390 B08640.120;32496 B08640.88;32922 B08640.109;33049 B08640.89;35067 B08640.121;35118 B08640.92;35368 B08640.111;35429 B08640.93;35514 B08640.122;35559 B08640.96;35597 B08640.113;35630 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-175411) 67108864, degreeTerms% "07362 1;07364 -1;19427 -1;19932 -1;20188 -1;20345 -1;23561 -1;23602 -1;23819 -1;23895 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -2;32496 -2;32922 -2;33049 -2;35067 -1;35118 -1;35368 -1;35429 -1;35514 -1;35559 -1;35597 -1;35630 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-195605) 33554432, degreeTerms% "07362 1;07363 -1;24180 -1;24602 -1;25211 -1;25288 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -1;32496 -1;32922 -1;33049 -1;32527 -1;34701 -1;34814 -1;34849 -1;35067 -2;35118 -2;35368 -2;35429 -2;35514 -1;35559 -1;35597 -1;35630 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07363 B08640.123;24180 B08640.124;24602 B08640.138;25211 B08640.102;25288 B08640.75;27575 B08640.117;27703 B08640.133;28611 B08640.103;28876 B08640.77;27575 B08640.125;27703 B08640.136;28611 B08640.104;28876 B08640.79;32390 B08640.118;32496 B08640.80;32922 B08640.105;33049 B08640.81;32527 B08640.126;34701 B08640.130;34814 B08640.110;34849 B08640.91;35067 B08640.121;35118 B08640.92;35368 B08640.111;35429 B08640.93;35067 B08640.127;35118 B08640.94;35368 B08640.112;35429 B08640.95;35514 B08640.122;35559 B08640.96;35597 B08640.113;35630 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-195605) 33554432, degreeTerms% "07362 1;07363 -1;24180 -1;24602 -1;25211 -1;25288 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -1;32496 -1;32922 -1;33049 -1;32527 -1;34701 -1;34814 -1;34849 -1;35067 -2;35118 -2;35368 -2;35429 -2;35514 -1;35559 -1;35597 -1;35630 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-357527) 16777216, degreeTerms% "07367 1;07372 -1;16849 -1;17509 -1;19935 -2;20347 -2;23603 -1;23897 -1;24604 -1;25289 -1;27707 -2;28878 -2;32497 -1;33051 -1;24618 -1;25296 -1;27715 -2;28894 -2;32504 -1;33059 -1;34704 -1;34851 -1;35122 -2;35434 -2;35563 -1;35633 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07372 B08640.65;16849 B08640.66;17509 B08640.67;19935 B08640.132;20347 B08640.69;19935 B08640.135;20347 B08640.71;23603 B08640.72;23897 B08640.73;24604 B08640.138;25289 B08640.75;27707 B08640.133;28878 B08640.77;27707 B08640.136;28878 B08640.79;32497 B08640.80;33051 B08640.81;24618 B08640.139;25296 B08640.83;27715 B08640.134;28894 B08640.85;27715 B08640.137;28894 B08640.87;32504 B08640.88;33059 B08640.89;34704 B08640.130;34851 B08640.91;35122 B08640.92;35434 B08640.93;35122 B08640.94;35434 B08640.95;35563 B08640.96;35633 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-788301) 67108864, degreeTerms% "07367 1;07371 -1;17306 -1;17509 -1;20190 -2;20347 -2;23821 -1;23897 -1;25212 -1;25289 -1;28613 -2;28878 -2;32924 -1;33051 -1;25220 -1;25296 -1;28629 -2;28894 -2;32932 -1;33059 -1;34816 -1;34851 -1;35373 -2;35434 -2;35600 -1;35633 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07371 B08640.65;17306 B08640.98;17509 B08640.67;20190 B08640.99;20347 B08640.69;20190 B08640.100;20347 B08640.71;23821 B08640.101;23897 B08640.73;25212 B08640.102;25289 B08640.75;28613 B08640.103;28878 B08640.77;28613 B08640.104;28878 B08640.79;32924 B08640.105;33051 B08640.81;25220 B08640.106;25296 B08640.83;28629 B08640.107;28894 B08640.85;28629 B08640.108;28894 B08640.87;32932 B08640.109;33059 B08640.89;34816 B08640.110;34851 B08640.91;35373 B08640.111;35434 B08640.93;35373 B08640.112;35434 B08640.95;35600 B08640.113;35633 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (262647) 67108864, degreeTerms% "07367 1;07370 -1;19429 -1;19935 -1;20190 -1;20347 -1;23562 -1;23603 -1;23821 -1;23897 -1;27579 -1;27707 -1;28613 -1;28878 -1;32391 -1;32497 -1;32924 -1;33051 -1;27587 -1;27715 -1;28629 -1;28894 -1;32398 -1;32504 -1;32932 -1;33059 -1;35071 -1;35122 -1;35373 -1;35434 -1;35518 -1;35563 -1;35600 -1;35633 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07370 B08640.114;19429 B08640.115;19935 B08640.132;20190 B08640.99;20347 B08640.69;23562 B08640.116;23603 B08640.72;23821 B08640.101;23897 B08640.73;27579 B08640.117;27707 B08640.133;28613 B08640.103;28878 B08640.77;32391 B08640.118;32497 B08640.80;32924 B08640.105;33051 B08640.81;27587 B08640.119;27715 B08640.134;28629 B08640.107;28894 B08640.85;32398 B08640.120;32504 B08640.88;32932 B08640.109;33059 B08640.89;35071 B08640.121;35122 B08640.92;35373 B08640.111;35434 B08640.93;35518 B08640.122;35563 B08640.96;35600 B08640.113;35633 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (262647) 67108864, degreeTerms% "07367 1;07370 -1;19429 -1;19935 -1;20190 -1;20347 -1;23562 -1;23603 -1;23821 -1;23897 -1;27579 -1;27707 -1;28613 -1;28878 -1;32391 -1;32497 -1;32924 -1;33051 -1;27587 -1;27715 -1;28629 -1;28894 -1;32398 -1;32504 -1;32932 -1;33059 -1;35071 -1;35122 -1;35373 -1;35434 -1;35518 -1;35563 -1;35600 -1;35633 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-153801) 67108864, degreeTerms% "07367 1;07369 -1;24176 -1;24604 -1;25212 -1;25289 -1;27579 -2;27707 -2;28613 -2;28878 -2;32391 -1;32497 -1;32924 -1;33051 -1;32525 -1;34704 -1;34816 -1;34851 -1;35071 -2;35122 -2;35373 -2;35434 -2;35518 -1;35563 -1;35600 -1;35633 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07369 B08640.65;24176 B08640.124;24604 B08640.138;25212 B08640.102;25289 B08640.75;27579 B08640.117;27707 B08640.133;28613 B08640.103;28878 B08640.77;27579 B08640.125;27707 B08640.136;28613 B08640.104;28878 B08640.79;32391 B08640.118;32497 B08640.80;32924 B08640.105;33051 B08640.81;32525 B08640.126;34704 B08640.130;34816 B08640.110;34851 B08640.91;35071 B08640.121;35122 B08640.92;35373 B08640.111;35434 B08640.93;35071 B08640.127;35122 B08640.94;35373 B08640.112;35434 B08640.95;35518 B08640.122;35563 B08640.96;35600 B08640.113;35633 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-61521) 16777216, degreeTerms% "07367 1;07368 -1;24207 -1;24618 -1;25220 -1;25296 -1;27587 -2;27715 -2;28629 -2;28894 -2;32398 -1;32504 -1;32932 -1;33059 -1;32525 -1;34704 -1;34816 -1;34851 -1;35071 -2;35122 -2;35373 -2;35434 -2;35518 -1;35563 -1;35600 -1;35633 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07368 B08640.65;24207 B08640.131;24618 B08640.139;25220 B08640.106;25296 B08640.83;27587 B08640.119;27715 B08640.134;28629 B08640.107;28894 B08640.85;27587 B08640.129;27715 B08640.137;28629 B08640.108;28894 B08640.87;32398 B08640.120;32504 B08640.88;32932 B08640.109;33059 B08640.89;32525 B08640.126;34704 B08640.130;34816 B08640.110;34851 B08640.91;35071 B08640.121;35122 B08640.92;35373 B08640.111;35434 B08640.93;35071 B08640.127;35122 B08640.94;35373 B08640.112;35434 B08640.95;35518 B08640.122;35563 B08640.96;35600 B08640.113;35633 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-254883) 33554432, degreeTerms% "07373 1;07378 -1;16850 -1;17510 -1;19936 -2;20348 -2;23604 -1;23898 -1;24606 -1;25291 -1;27708 -2;28879 -2;32498 -1;33052 -1;24616 -1;25295 -1;27714 -2;28893 -2;32503 -1;33058 -1;34705 -1;34852 -1;35123 -2;35435 -2;35564 -1;35634 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07378 B08640.65;16850 B08640.66;17510 B08640.67;19936 B08640.132;20348 B08640.69;19936 B08640.135;20348 B08640.71;23604 B08640.72;23898 B08640.73;24606 B08640.138;25291 B08640.75;27708 B08640.133;28879 B08640.77;27708 B08640.136;28879 B08640.79;32498 B08640.80;33052 B08640.81;24616 B08640.139;25295 B08640.83;27714 B08640.134;28893 B08640.85;27714 B08640.137;28893 B08640.87;32503 B08640.88;33058 B08640.89;34705 B08640.130;34852 B08640.91;35123 B08640.92;35435 B08640.93;35123 B08640.94;35435 B08640.95;35564 B08640.96;35634 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-684121) 67108864, degreeTerms% "07373 1;07377 -1;17307 -1;17510 -1;20191 -2;20348 -2;23822 -1;23898 -1;25214 -1;25291 -1;28614 -2;28879 -2;32925 -1;33052 -1;25218 -1;25295 -1;28628 -2;28893 -2;32931 -1;33058 -1;34817 -1;34852 -1;35374 -2;35435 -2;35601 -1;35634 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07377 B08640.65;17307 B08640.140;17510 B08640.67;20191 B08640.99;20348 B08640.69;20191 B08640.100;20348 B08640.71;23822 B08640.101;23898 B08640.73;25214 B08640.102;25291 B08640.75;28614 B08640.103;28879 B08640.77;28614 B08640.104;28879 B08640.79;32925 B08640.105;33052 B08640.81;25218 B08640.106;25295 B08640.83;28628 B08640.107;28893 B08640.85;28628 B08640.108;28893 B08640.87;32931 B08640.109;33058 B08640.89;34817 B08640.110;34852 B08640.91;35374 B08640.111;35435 B08640.93;35374 B08640.112;35435 B08640.95;35601 B08640.113;35634 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-306333) 67108864, degreeTerms% "07373 1;07376 -1;19430 -1;19936 -1;20191 -1;20348 -1;23563 -1;23604 -1;23822 -1;23898 -1;27580 -1;27708 -1;28614 -1;28879 -1;32392 -1;32498 -1;32925 -1;33052 -1;27586 -1;27714 -1;28628 -1;28893 -1;32397 -1;32503 -1;32931 -1;33058 -1;35072 -1;35123 -1;35374 -1;35435 -1;35519 -1;35564 -1;35601 -1;35634 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07376 B08640.114;19430 B08640.115;19936 B08640.132;20191 B08640.99;20348 B08640.69;23563 B08640.116;23604 B08640.72;23822 B08640.101;23898 B08640.73;27580 B08640.117;27708 B08640.133;28614 B08640.103;28879 B08640.77;32392 B08640.118;32498 B08640.80;32925 B08640.105;33052 B08640.81;27586 B08640.119;27714 B08640.134;28628 B08640.107;28893 B08640.85;32397 B08640.120;32503 B08640.88;32931 B08640.109;33058 B08640.89;35072 B08640.121;35123 B08640.92;35374 B08640.111;35435 B08640.93;35519 B08640.122;35564 B08640.96;35601 B08640.113;35634 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-306333) 67108864, degreeTerms% "07373 1;07376 -1;19430 -1;19936 -1;20191 -1;20348 -1;23563 -1;23604 -1;23822 -1;23898 -1;27580 -1;27708 -1;28614 -1;28879 -1;32392 -1;32498 -1;32925 -1;33052 -1;27586 -1;27714 -1;28628 -1;28893 -1;32397 -1;32503 -1;32931 -1;33058 -1;35072 -1;35123 -1;35374 -1;35435 -1;35519 -1;35564 -1;35601 -1;35634 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-381155) 33554432, degreeTerms% "07373 1;07375 -1;24181 -1;24606 -1;25214 -1;25291 -1;27580 -2;27708 -2;28614 -2;28879 -2;32392 -1;32498 -1;32925 -1;33052 -1;32528 -1;34705 -1;34817 -1;34852 -1;35072 -2;35123 -2;35374 -2;35435 -2;35519 -1;35564 -1;35601 -1;35634 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07375 B08640.65;24181 B08640.124;24606 B08640.138;25214 B08640.102;25291 B08640.75;27580 B08640.117;27708 B08640.133;28614 B08640.103;28879 B08640.77;27580 B08640.125;27708 B08640.136;28614 B08640.104;28879 B08640.79;32392 B08640.118;32498 B08640.80;32925 B08640.105;33052 B08640.81;32528 B08640.126;34705 B08640.130;34817 B08640.110;34852 B08640.91;35072 B08640.121;35123 B08640.92;35374 B08640.111;35435 B08640.93;35072 B08640.127;35123 B08640.94;35374 B08640.112;35435 B08640.95;35519 B08640.122;35564 B08640.96;35601 B08640.113;35634 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-324809) 33554432, degreeTerms% "07373 1;07374 -1;24187 -1;24616 -1;25218 -1;25295 -1;27586 -2;27714 -2;28628 -2;28893 -2;32397 -1;32503 -1;32931 -1;33058 -1;32528 -1;34705 -1;34817 -1;34852 -1;35072 -2;35123 -2;35374 -2;35435 -2;35519 -1;35564 -1;35601 -1;35634 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07374 B08640.65;24187 B08640.131;24616 B08640.139;25218 B08640.106;25295 B08640.83;27586 B08640.119;27714 B08640.134;28628 B08640.107;28893 B08640.85;27586 B08640.129;27714 B08640.137;28628 B08640.108;28893 B08640.87;32397 B08640.120;32503 B08640.88;32931 B08640.109;33058 B08640.89;32528 B08640.126;34705 B08640.130;34817 B08640.110;34852 B08640.91;35072 B08640.121;35123 B08640.92;35374 B08640.111;35435 B08640.93;35072 B08640.127;35123 B08640.94;35374 B08640.112;35435 B08640.95;35519 B08640.122;35564 B08640.96;35601 B08640.113;35634 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-908103) 67108864, degreeTerms% "07379 1;07384 -1;16851 -1;17511 -1;19934 -2;20350 -2;23605 -1;23900 -1;24607 -1;25292 -1;27706 -2;28881 -2;32501 -1;33055 -1;24619 -1;25297 -1;27713 -2;28896 -2;32507 -1;33062 -1;34706 -1;34853 -1;35124 -2;35436 -2;35565 -1;35635 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07384 B08640.65;16851 B08640.66;17511 B08640.67;19934 B08640.132;20350 B08640.69;19934 B08640.135;20350 B08640.71;23605 B08640.72;23900 B08640.73;24607 B08640.138;25292 B08640.75;27706 B08640.133;28881 B08640.77;27706 B08640.136;28881 B08640.79;32501 B08640.80;33055 B08640.81;24619 B08640.139;25297 B08640.83;27713 B08640.134;28896 B08640.85;27713 B08640.137;28896 B08640.87;32507 B08640.88;33062 B08640.89;34706 B08640.130;34853 B08640.91;35124 B08640.92;35436 B08640.93;35124 B08640.94;35436 B08640.95;35565 B08640.96;35635 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-620339) 67108864, degreeTerms% "07379 1;07383 -1;17319 -1;17511 -1;20193 -2;20350 -2;23824 -1;23900 -1;25215 -1;25292 -1;28616 -2;28881 -2;32928 -1;33055 -1;25221 -1;25297 -1;28631 -2;28896 -2;32935 -1;33062 -1;34820 -1;34853 -1;35375 -2;35436 -2;35602 -1;35635 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07383 B08640.65;17319 B08640.98;17511 B08640.67;20193 B08640.99;20350 B08640.69;20193 B08640.100;20350 B08640.71;23824 B08640.101;23900 B08640.73;25215 B08640.102;25292 B08640.75;28616 B08640.103;28881 B08640.77;28616 B08640.104;28881 B08640.79;32928 B08640.105;33055 B08640.81;25221 B08640.106;25297 B08640.83;28631 B08640.107;28896 B08640.85;28631 B08640.108;28896 B08640.87;32935 B08640.109;33062 B08640.89;34820 B08640.110;34853 B08640.91;35375 B08640.111;35436 B08640.93;35375 B08640.112;35436 B08640.95;35602 B08640.113;35635 B08640.97"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-780985) 67108864, degreeTerms% "07379 1;07382 -1;19414 -1;19934 -1;20193 -1;20350 -1;23564 -1;23605 -1;23824 -1;23900 -1;27578 -1;27706 -1;28616 -1;28881 -1;32395 -1;32501 -1;32928 -1;33055 -1;27585 -1;27713 -1;28631 -1;28896 -1;32401 -1;32507 -1;32935 -1;33062 -1;35073 -1;35124 -1;35375 -1;35436 -1;35520 -1;35565 -1;35602 -1;35635 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07382 B08640.114;19414 B08640.115;19934 B08640.132;20193 B08640.99;20350 B08640.69;23564 B08640.116;23605 B08640.72;23824 B08640.101;23900 B08640.73;27578 B08640.117;27706 B08640.133;28616 B08640.103;28881 B08640.77;32395 B08640.118;32501 B08640.80;32928 B08640.105;33055 B08640.81;27585 B08640.119;27713 B08640.134;28631 B08640.107;28896 B08640.85;32401 B08640.120;32507 B08640.88;32935 B08640.109;33062 B08640.89;35073 B08640.121;35124 B08640.92;35375 B08640.111;35436 B08640.93;35520 B08640.122;35565 B08640.96;35602 B08640.113;35635 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-780985) 67108864, degreeTerms% "07379 1;07382 -1;19414 -1;19934 -1;20193 -1;20350 -1;23564 -1;23605 -1;23824 -1;23900 -1;27578 -1;27706 -1;28616 -1;28881 -1;32395 -1;32501 -1;32928 -1;33055 -1;27585 -1;27713 -1;28631 -1;28896 -1;32401 -1;32507 -1;32935 -1;33062 -1;35073 -1;35124 -1;35375 -1;35436 -1;35520 -1;35565 -1;35602 -1;35635 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-50839) 2097152, degreeTerms% "07379 1;07381 -1;24182 -1;24607 -1;25215 -1;25292 -1;27578 -2;27706 -2;28616 -2;28881 -2;32395 -1;32501 -1;32928 -1;33055 -1;32532 -1;34706 -1;34820 -1;34853 -1;35073 -2;35124 -2;35375 -2;35436 -2;35520 -1;35565 -1;35602 -1;35635 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07381 B08640.65;24182 B08640.124;24607 B08640.138;25215 B08640.102;25292 B08640.75;27578 B08640.117;27706 B08640.133;28616 B08640.103;28881 B08640.77;27578 B08640.125;27706 B08640.136;28616 B08640.104;28881 B08640.79;32395 B08640.118;32501 B08640.80;32928 B08640.105;33055 B08640.81;32532 B08640.126;34706 B08640.130;34820 B08640.110;34853 B08640.91;35073 B08640.121;35124 B08640.92;35375 B08640.111;35436 B08640.93;35073 B08640.127;35124 B08640.94;35375 B08640.112;35436 B08640.95;35520 B08640.122;35565 B08640.96;35602 B08640.113;35635 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1255741) 33554432, degreeTerms% "07379 1;07380 -1;24208 -1;24619 -1;25221 -1;25297 -1;27585 -2;27713 -2;28631 -2;28896 -2;32401 -1;32507 -1;32935 -1;33062 -1;32532 -1;34706 -1;34820 -1;34853 -1;35073 -2;35124 -2;35375 -2;35436 -2;35520 -1;35565 -1;35602 -1;35635 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07380 B08640.65;24208 B08640.131;24619 B08640.139;25221 B08640.106;25297 B08640.83;27585 B08640.119;27713 B08640.134;28631 B08640.107;28896 B08640.85;27585 B08640.129;27713 B08640.137;28631 B08640.108;28896 B08640.87;32401 B08640.120;32507 B08640.88;32935 B08640.109;33062 B08640.89;32532 B08640.126;34706 B08640.130;34820 B08640.110;34853 B08640.91;35073 B08640.121;35124 B08640.92;35375 B08640.111;35436 B08640.93;35073 B08640.127;35124 B08640.94;35375 B08640.112;35436 B08640.95;35520 B08640.122;35565 B08640.96;35602 B08640.113;35635 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-824629) 33554432, degreeTerms% "07385 1;07390 -1;16855 -1;17512 -1;19937 -2;20355 -2;23606 -1;23905 -1;24620 -1;25299 -1;27717 -2;28904 -2;32508 -1;33069 -1;24623 -1;25304 -1;27722 -2;28909 -2;32513 -1;33074 -1;34711 -1;34857 -1;35134 -2;35451 -2;35576 -1;35636 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07390 B08640.65;16855 B08640.66;17512 B08640.67;19937 B08640.68;20355 B08640.69;19937 B08640.70;20355 B08640.71;23606 B08640.72;23905 B08640.73;24620 B08640.74;25299 B08640.75;27717 B08640.76;28904 B08640.77;27717 B08640.78;28904 B08640.79;32508 B08640.80;33069 B08640.81;24623 B08640.82;25304 B08640.83;27722 B08640.84;28909 B08640.85;27722 B08640.86;28909 B08640.87;32513 B08640.88;33074 B08640.89;34711 B08640.130;34857 B08640.91;35134 B08640.92;35451 B08640.93;35134 B08640.94;35451 B08640.95;35576 B08640.96;35636 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-822223) 33554432, degreeTerms% "07385 1;07389 -1;17302 -1;17512 -1;20198 -2;20355 -2;23829 -1;23905 -1;25223 -1;25299 -1;28639 -2;28904 -2;32942 -1;33069 -1;25232 -1;25304 -1;28644 -2;28909 -2;32947 -1;33074 -1;34825 -1;34857 -1;35390 -2;35451 -2;35603 -1;35636 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07389 B08640.65;17302 B08640.98;17512 B08640.67;20198 B08640.99;20355 B08640.69;20198 B08640.100;20355 B08640.71;23829 B08640.101;23905 B08640.73;25223 B08640.102;25299 B08640.75;28639 B08640.103;28904 B08640.77;28639 B08640.104;28904 B08640.79;32942 B08640.105;33069 B08640.81;25232 B08640.106;25304 B08640.83;28644 B08640.107;28909 B08640.85;28644 B08640.108;28909 B08640.87;32947 B08640.109;33074 B08640.89;34825 B08640.110;34857 B08640.91;35390 B08640.111;35451 B08640.93;35390 B08640.112;35451 B08640.95;35603 B08640.113;35636 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5289) 4194304, degreeTerms% "07385 1;07388 -1;19433 -1;19937 -1;20198 -1;20355 -1;23566 -1;23606 -1;23829 -1;23905 -1;27604 -1;27717 -1;28639 -1;28904 -1;32402 -1;32508 -1;32942 -1;33069 -1;27607 -1;27722 -1;28644 -1;28909 -1;32407 -1;32513 -1;32947 -1;33074 -1;35083 -1;35134 -1;35390 -1;35451 -1;35531 -1;35576 -1;35603 -1;35636 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07388 B08640.114;19433 B08640.115;19937 B08640.68;20198 B08640.99;20355 B08640.69;23566 B08640.116;23606 B08640.72;23829 B08640.101;23905 B08640.73;27604 B08640.117;27717 B08640.76;28639 B08640.103;28904 B08640.77;32402 B08640.118;32508 B08640.80;32942 B08640.105;33069 B08640.81;27607 B08640.119;27722 B08640.84;28644 B08640.107;28909 B08640.85;32407 B08640.120;32513 B08640.88;32947 B08640.109;33074 B08640.89;35083 B08640.121;35134 B08640.92;35390 B08640.111;35451 B08640.93;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5289) 4194304, degreeTerms% "07385 1;07388 -1;19433 -1;19937 -1;20198 -1;20355 -1;23566 -1;23606 -1;23829 -1;23905 -1;27604 -1;27717 -1;28639 -1;28904 -1;32402 -1;32508 -1;32942 -1;33069 -1;27607 -1;27722 -1;28644 -1;28909 -1;32407 -1;32513 -1;32947 -1;33074 -1;35083 -1;35134 -1;35390 -1;35451 -1;35531 -1;35576 -1;35603 -1;35636 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-567803) 67108864, degreeTerms% "07385 1;07387 -1;24183 -1;24620 -1;25223 -1;25299 -1;27604 -2;27717 -2;28639 -2;28904 -2;32402 -1;32508 -1;32942 -1;33069 -1;32533 -1;34711 -1;34825 -1;34857 -1;35083 -2;35134 -2;35390 -2;35451 -2;35531 -1;35576 -1;35603 -1;35636 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07387 B08640.65;24183 B08640.124;24620 B08640.74;25223 B08640.102;25299 B08640.75;27604 B08640.117;27717 B08640.76;28639 B08640.103;28904 B08640.77;27604 B08640.125;27717 B08640.78;28639 B08640.104;28904 B08640.79;32402 B08640.118;32508 B08640.80;32942 B08640.105;33069 B08640.81;32533 B08640.126;34711 B08640.130;34825 B08640.110;34857 B08640.91;35083 B08640.121;35134 B08640.92;35390 B08640.111;35451 B08640.93;35083 B08640.127;35134 B08640.94;35390 B08640.112;35451 B08640.95;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1204455) 67108864, degreeTerms% "07385 1;07386 -1;24209 -1;24623 -1;25232 -1;25304 -1;27607 -2;27722 -2;28644 -2;28909 -2;32407 -1;32513 -1;32947 -1;33074 -1;32533 -1;34711 -1;34825 -1;34857 -1;35083 -2;35134 -2;35390 -2;35451 -2;35531 -1;35576 -1;35603 -1;35636 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07386 B08640.65;24209 B08640.131;24623 B08640.82;25232 B08640.106;25304 B08640.83;27607 B08640.119;27722 B08640.84;28644 B08640.107;28909 B08640.85;27607 B08640.129;27722 B08640.86;28644 B08640.108;28909 B08640.87;32407 B08640.120;32513 B08640.88;32947 B08640.109;33074 B08640.89;32533 B08640.126;34711 B08640.130;34825 B08640.110;34857 B08640.91;35083 B08640.121;35134 B08640.92;35390 B08640.111;35451 B08640.93;35083 B08640.127;35134 B08640.94;35390 B08640.112;35451 B08640.95;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-605779) 67108864, degreeTerms% "07391 1;07395 -1;16856 -1;17513 -1;19938 -2;20356 -2;23607 -1;23906 -1;24621 -2;25301 -2;27718 -4;28905 -4;32509 -2;33070 -2;34712 -1;34858 -1;35135 -2;35452 -2;35577 -1;35637 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07395 B08640.65;16856 B08640.66;17513 B08640.67;19938 B08640.68;20356 B08640.69;19938 B08640.70;20356 B08640.71;23607 B08640.72;23906 B08640.73;24621 B08640.74;25301 B08640.75;27718 B08640.76;28905 B08640.77;27718 B08640.78;28905 B08640.79;32509 B08640.80;33070 B08640.81;24621 B08640.82;25301 B08640.83;27718 B08640.84;28905 B08640.85;27718 B08640.86;28905 B08640.87;32509 B08640.88;33070 B08640.89;34712 B08640.90;34858 B08640.91;35135 B08640.92;35452 B08640.93;35135 B08640.94;35452 B08640.95;35577 B08640.96;35637 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-499295) 67108864, degreeTerms% "07391 1;07394 -1;17303 -1;17513 -1;20199 -2;20356 -2;23830 -1;23906 -1;25225 -2;25301 -2;28640 -4;28905 -4;32943 -2;33070 -2;34826 -1;34858 -1;35391 -2;35452 -2;35604 -1;35637 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07394 B08640.65;17303 B08640.98;17513 B08640.67;20199 B08640.99;20356 B08640.69;20199 B08640.100;20356 B08640.71;23830 B08640.101;23906 B08640.73;25225 B08640.102;25301 B08640.75;28640 B08640.103;28905 B08640.77;28640 B08640.104;28905 B08640.79;32943 B08640.105;33070 B08640.81;25225 B08640.106;25301 B08640.83;28640 B08640.107;28905 B08640.85;28640 B08640.108;28905 B08640.87;32943 B08640.109;33070 B08640.89;34826 B08640.110;34858 B08640.91;35391 B08640.111;35452 B08640.93;35391 B08640.112;35452 B08640.95;35604 B08640.113;35637 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-756913) 67108864, degreeTerms% "07391 1;07393 -1;19434 -1;19938 -1;20199 -1;20356 -1;23567 -1;23607 -1;23830 -1;23906 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -2;32509 -2;32943 -2;33070 -2;35084 -1;35135 -1;35391 -1;35452 -1;35532 -1;35577 -1;35604 -1;35637 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07393 B08640.114;19434 B08640.115;19938 B08640.68;20199 B08640.99;20356 B08640.69;23567 B08640.116;23607 B08640.72;23830 B08640.101;23906 B08640.73;27605 B08640.117;27718 B08640.76;28640 B08640.103;28905 B08640.77;32403 B08640.118;32509 B08640.80;32943 B08640.105;33070 B08640.81;27605 B08640.119;27718 B08640.84;28640 B08640.107;28905 B08640.85;32403 B08640.120;32509 B08640.88;32943 B08640.109;33070 B08640.89;35084 B08640.121;35135 B08640.92;35391 B08640.111;35452 B08640.93;35532 B08640.122;35577 B08640.96;35604 B08640.113;35637 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-756913) 67108864, degreeTerms% "07391 1;07393 -1;19434 -1;19938 -1;20199 -1;20356 -1;23567 -1;23607 -1;23830 -1;23906 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -2;32509 -2;32943 -2;33070 -2;35084 -1;35135 -1;35391 -1;35452 -1;35532 -1;35577 -1;35604 -1;35637 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-135733) 33554432, degreeTerms% "07391 1;07392 -1;24188 -1;24621 -1;25225 -1;25301 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -1;32509 -1;32943 -1;33070 -1;32535 -1;34712 -1;34826 -1;34858 -1;35084 -2;35135 -2;35391 -2;35452 -2;35532 -1;35577 -1;35604 -1;35637 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07392 B08640.123;24188 B08640.124;24621 B08640.74;25225 B08640.102;25301 B08640.75;27605 B08640.117;27718 B08640.76;28640 B08640.103;28905 B08640.77;27605 B08640.125;27718 B08640.78;28640 B08640.104;28905 B08640.79;32403 B08640.118;32509 B08640.80;32943 B08640.105;33070 B08640.81;32535 B08640.126;34712 B08640.90;34826 B08640.110;34858 B08640.91;35084 B08640.121;35135 B08640.92;35391 B08640.111;35452 B08640.93;35084 B08640.127;35135 B08640.94;35391 B08640.112;35452 B08640.95;35532 B08640.122;35577 B08640.96;35604 B08640.113;35637 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-135733) 33554432, degreeTerms% "07391 1;07392 -1;24188 -1;24621 -1;25225 -1;25301 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -1;32509 -1;32943 -1;33070 -1;32535 -1;34712 -1;34826 -1;34858 -1;35084 -2;35135 -2;35391 -2;35452 -2;35532 -1;35577 -1;35604 -1;35637 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1076825) 67108864, degreeTerms% "07396 1;07401 -1;16857 -1;17514 -1;19939 -2;20358 -2;23608 -1;23908 -1;24622 -1;25302 -1;27720 -2;28907 -2;32512 -1;33073 -1;24625 -1;25305 -1;27723 -2;28911 -2;32516 -1;33077 -1;34714 -1;34861 -1;35136 -2;35453 -2;35578 -1;35638 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07401 B08640.65;16857 B08640.66;17514 B08640.67;19939 B08640.68;20358 B08640.69;19939 B08640.70;20358 B08640.71;23608 B08640.72;23908 B08640.73;24622 B08640.74;25302 B08640.75;27720 B08640.76;28907 B08640.77;27720 B08640.78;28907 B08640.79;32512 B08640.80;33073 B08640.81;24625 B08640.82;25305 B08640.83;27723 B08640.84;28911 B08640.85;27723 B08640.86;28911 B08640.87;32516 B08640.88;33077 B08640.89;34714 B08640.130;34861 B08640.91;35136 B08640.92;35453 B08640.93;35136 B08640.94;35453 B08640.95;35578 B08640.96;35638 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-768827) 33554432, degreeTerms% "07396 1;07400 -1;17308 -1;17514 -1;20201 -2;20358 -2;23832 -1;23908 -1;25226 -1;25302 -1;28642 -2;28907 -2;32946 -1;33073 -1;25233 -1;25305 -1;28646 -2;28911 -2;32950 -1;33077 -1;34829 -1;34861 -1;35392 -2;35453 -2;35605 -1;35638 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07400 B08640.65;17308 B08640.98;17514 B08640.67;20201 B08640.99;20358 B08640.69;20201 B08640.100;20358 B08640.71;23832 B08640.101;23908 B08640.73;25226 B08640.102;25302 B08640.75;28642 B08640.103;28907 B08640.77;28642 B08640.104;28907 B08640.79;32946 B08640.105;33073 B08640.81;25233 B08640.106;25305 B08640.83;28646 B08640.107;28911 B08640.85;28646 B08640.108;28911 B08640.87;32950 B08640.109;33077 B08640.89;34829 B08640.110;34861 B08640.91;35392 B08640.111;35453 B08640.93;35392 B08640.112;35453 B08640.95;35605 B08640.113;35638 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-661321) 33554432, degreeTerms% "07396 1;07399 -1;19416 -1;19939 -1;20201 -1;20358 -1;23568 -1;23608 -1;23832 -1;23908 -1;27601 -1;27720 -1;28642 -1;28907 -1;32406 -1;32512 -1;32946 -1;33073 -1;27602 -1;27723 -1;28646 -1;28911 -1;32410 -1;32516 -1;32950 -1;33077 -1;35085 -1;35136 -1;35392 -1;35453 -1;35533 -1;35578 -1;35605 -1;35638 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07399 B08640.114;19416 B08640.115;19939 B08640.68;20201 B08640.99;20358 B08640.69;23568 B08640.116;23608 B08640.72;23832 B08640.101;23908 B08640.73;27601 B08640.117;27720 B08640.76;28642 B08640.103;28907 B08640.77;32406 B08640.118;32512 B08640.80;32946 B08640.105;33073 B08640.81;27602 B08640.119;27723 B08640.84;28646 B08640.107;28911 B08640.85;32410 B08640.120;32516 B08640.88;32950 B08640.109;33077 B08640.89;35085 B08640.121;35136 B08640.92;35392 B08640.111;35453 B08640.93;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-661321) 33554432, degreeTerms% "07396 1;07399 -1;19416 -1;19939 -1;20201 -1;20358 -1;23568 -1;23608 -1;23832 -1;23908 -1;27601 -1;27720 -1;28642 -1;28907 -1;32406 -1;32512 -1;32946 -1;33073 -1;27602 -1;27723 -1;28646 -1;28911 -1;32410 -1;32516 -1;32950 -1;33077 -1;35085 -1;35136 -1;35392 -1;35453 -1;35533 -1;35578 -1;35605 -1;35638 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-633003) 67108864, degreeTerms% "07396 1;07398 -1;24189 -1;24622 -1;25226 -1;25302 -1;27601 -2;27720 -2;28642 -2;28907 -2;32406 -1;32512 -1;32946 -1;33073 -1;32539 -1;34714 -1;34829 -1;34861 -1;35085 -2;35136 -2;35392 -2;35453 -2;35533 -1;35578 -1;35605 -1;35638 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07398 B08640.65;24189 B08640.124;24622 B08640.74;25226 B08640.102;25302 B08640.75;27601 B08640.117;27720 B08640.76;28642 B08640.103;28907 B08640.77;27601 B08640.125;27720 B08640.78;28642 B08640.104;28907 B08640.79;32406 B08640.118;32512 B08640.80;32946 B08640.105;33073 B08640.81;32539 B08640.126;34714 B08640.130;34829 B08640.110;34861 B08640.91;35085 B08640.121;35136 B08640.92;35392 B08640.111;35453 B08640.93;35085 B08640.127;35136 B08640.94;35392 B08640.112;35453 B08640.95;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1194643) 67108864, degreeTerms% "07396 1;07397 -1;24210 -1;24625 -1;25233 -1;25305 -1;27602 -2;27723 -2;28646 -2;28911 -2;32410 -1;32516 -1;32950 -1;33077 -1;32539 -1;34714 -1;34829 -1;34861 -1;35085 -2;35136 -2;35392 -2;35453 -2;35533 -1;35578 -1;35605 -1;35638 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07397 B08640.65;24210 B08640.131;24625 B08640.82;25233 B08640.106;25305 B08640.83;27602 B08640.119;27723 B08640.84;28646 B08640.107;28911 B08640.85;27602 B08640.129;27723 B08640.86;28646 B08640.108;28911 B08640.87;32410 B08640.120;32516 B08640.88;32950 B08640.109;33077 B08640.89;32539 B08640.126;34714 B08640.130;34829 B08640.110;34861 B08640.91;35085 B08640.121;35136 B08640.92;35392 B08640.111;35453 B08640.93;35085 B08640.127;35136 B08640.94;35392 B08640.112;35453 B08640.95;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1211043) 67108864, degreeTerms% "07402 1;07406 -1;16858 -1;17515 -1;19937 -2;20361 -2;23609 -1;23912 -1;24626 -2;25307 -2;27722 -4;28916 -4;32523 -2;33084 -2;34715 -1;34862 -1;35137 -2;35454 -2;35579 -1;35639 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07406 B08640.65;16858 B08640.66;17515 B08640.67;19937 B08640.132;20361 B08640.69;19937 B08640.135;20361 B08640.71;23609 B08640.72;23912 B08640.73;24626 B08640.74;25307 B08640.75;27722 B08640.133;28916 B08640.77;27722 B08640.136;28916 B08640.79;32523 B08640.80;33084 B08640.81;24626 B08640.82;25307 B08640.83;27722 B08640.134;28916 B08640.85;27722 B08640.137;28916 B08640.87;32523 B08640.88;33084 B08640.89;34715 B08640.130;34862 B08640.91;35137 B08640.92;35454 B08640.93;35137 B08640.94;35454 B08640.95;35579 B08640.96;35639 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-79853) 16777216, degreeTerms% "07402 1;07405 -1;17320 -1;17515 -1;20204 -2;20361 -2;23836 -1;23912 -1;25235 -2;25307 -2;28651 -4;28916 -4;32957 -2;33084 -2;34833 -1;34862 -1;35393 -2;35454 -2;35606 -1;35639 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07405 B08640.65;17320 B08640.98;17515 B08640.67;20204 B08640.99;20361 B08640.69;20204 B08640.100;20361 B08640.71;23836 B08640.101;23912 B08640.73;25235 B08640.102;25307 B08640.75;28651 B08640.103;28916 B08640.77;28651 B08640.104;28916 B08640.79;32957 B08640.105;33084 B08640.81;25235 B08640.106;25307 B08640.83;28651 B08640.107;28916 B08640.85;28651 B08640.108;28916 B08640.87;32957 B08640.109;33084 B08640.89;34833 B08640.110;34862 B08640.91;35393 B08640.111;35454 B08640.93;35393 B08640.112;35454 B08640.95;35606 B08640.113;35639 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-277397) 67108864, degreeTerms% "07402 1;07404 -1;19411 -1;19937 -1;20204 -1;20361 -1;23570 -1;23609 -1;23836 -1;23912 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -2;32523 -2;32957 -2;33084 -2;35086 -1;35137 -1;35393 -1;35454 -1;35534 -1;35579 -1;35606 -1;35639 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07404 B08640.114;19411 B08640.115;19937 B08640.132;20204 B08640.99;20361 B08640.69;23570 B08640.116;23609 B08640.72;23836 B08640.101;23912 B08640.73;27600 B08640.117;27722 B08640.133;28651 B08640.103;28916 B08640.77;32417 B08640.118;32523 B08640.80;32957 B08640.105;33084 B08640.81;27600 B08640.119;27722 B08640.134;28651 B08640.107;28916 B08640.85;32417 B08640.120;32523 B08640.88;32957 B08640.109;33084 B08640.89;35086 B08640.121;35137 B08640.92;35393 B08640.111;35454 B08640.93;35534 B08640.122;35579 B08640.96;35606 B08640.113;35639 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-277397) 67108864, degreeTerms% "07402 1;07404 -1;19411 -1;19937 -1;20204 -1;20361 -1;23570 -1;23609 -1;23836 -1;23912 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -2;32523 -2;32957 -2;33084 -2;35086 -1;35137 -1;35393 -1;35454 -1;35534 -1;35579 -1;35606 -1;35639 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows08752
end
end

/- ENReplay.Batches.Degree.B0137 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 -1;35579 -1;35606 -1;35639 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07403 B08640.123;24211 B08640.124;24626 B08640.74;25235 B08640.102;25307 B08640.75;27600 B08640.117;27722 B08640.133;28651 B08640.103;28916 B08640.77;27600 B08640.125;27722 B08640.136;28651 B08640.104;28916 B08640.79;32417 B08640.118;32523 B08640.80;32957 B08640.105;33084 B08640.81;32551 B08640.126;34715 B08640.130;34833 B08640.110;34862 B08640.91;35086 B08640.121;35137 B08640.92;35393 B08640.111;35454 B08640.93;35086 B08640.127;35137 B08640.94;35393 B08640.112;35454 B08640.95;35534 B08640.122;35579 B08640.96;35606 B08640.113;35639 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 -1;35579 -1;35606 -1;35639 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (7144177) 67108864, degreeTerms% "01698 1;01707 -1;04321 -1;04450 -1;07714 -1;08070 -1;07783 -2;08109 -2;11118 -2;11528 -2;11171 -1;11578 -1;11789 -1;11884 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01707 B08640.141;04321 B08640.142;04450 B08640.143;07714 B08640.144;08070 B08640.145;07783 B08640.146;08109 B08640.147;11118 B08640.148;11528 B08640.149;07783 B08640.150;08109 B08640.151;11118 B08640.152;11528 B08640.153;11171 B08640.154;11578 B08640.155;11789 B08640.156;11884 B08640.157"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-913481) 16777216, degreeTerms% "01698 1;01703 -1;04363 -1;04450 -1;07825 -1;08070 -1;07843 -2;08109 -2;11199 -2;11528 -2;11231 -1;11578 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01703 B08640.141;04363 B08640.158;04450 B08640.143;07825 B08640.159;08070 B08640.145;07843 B08640.160;08109 B08640.147;11199 B08640.161;11528 B08640.149;07843 B08640.162;08109 B08640.151;11199 B08640.163;11528 B08640.153;11231 B08640.164;11578 B08640.155;11824 B08640.165;11884 B08640.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2464953) 33554432, degreeTerms% "01698 1;01700 -1;07410 -1;07714 -1;07825 -1;08070 -1;10932 -2;11118 -2;11199 -2;11528 -2;11763 -1;11789 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01700 B08640.141;07410 B08640.166;07714 B08640.144;07825 B08640.159;08070 B08640.145;10932 B08640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10932 B08640.168;11118 B08640.152;11199 B08640.163;11528 B08640.153;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01699 B08640.170;07440 B08640.171;07783 B08640.146;07843 B08640.160;08109 B08640.147;10932 B08640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10957 B08640.172;11171 B08640.154;11231 B08640.164;11578 B08640.155;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (381729) 67108864, degreeTerms% "07407 1;07412 -1;17056 -1;17516 -1;18986 -1;20362 -1;20205 -1;20656 -1;23689 -1;23913 -1;24756 -2;25310 -2;26106 -2;28919 -2;29709 -2;29915 -2;33172 -2;33843 -2;30485 -1;35146 -1;30631 -1;35660 -1;35708 -1;35746 -1;35807 -1;35852 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07412 B08640.173;17056 B08640.174;17516 B08640.175;18986 B08640.176;20362 B08640.177;20205 B08640.178;20656 B08640.179;23689 B08640.180;23913 B08640.181;24756 B08640.182;25310 B08640.183;26106 B08640.184;28919 B08640.185;29709 B08640.186;29915 B08640.187;33172 B08640.188;33843 B08640.189;24756 B08640.190;25310 B08640.191;26106 B08640.192;28919 B08640.193;29709 B08640.194;29915 B08640.195;33172 B08640.196;33843 B08640.197;30485 B08640.198;35146 B08640.199;30631 B08640.200;35660 B08640.201;35708 B08640.202;35746 B08640.203;35807 B08640.204;35852 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1310337) 16777216, degreeTerms% "07407 1;07411 -1;17073 -1;17516 -1;18993 -1;20362 -1;20225 -1;20656 -1;23712 -1;23913 -1;24786 -2;25310 -2;26116 -2;28919 -2;29733 -2;29915 -2;33199 -2;33843 -2;30492 -1;35146 -1;30639 -1;35660 -1;35719 -1;35746 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07411 B08640.173;17073 B08640.206;17516 B08640.175;18993 B08640.207;20362 B08640.177;20225 B08640.208;20656 B08640.179;23712 B08640.209;23913 B08640.181;24786 B08640.210;25310 B08640.183;26116 B08640.211;28919 B08640.185;29733 B08640.212;29915 B08640.187;33199 B08640.213;33843 B08640.189;24786 B08640.214;25310 B08640.191;26116 B08640.215;28919 B08640.193;29733 B08640.216;29915 B08640.195;33199 B08640.217;33843 B08640.197;30492 B08640.218;35146 B08640.199;30639 B08640.219;35660 B08640.201;35719 B08640.220;35746 B08640.203;35818 B08640.221;35852 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2950045968590316679310688059566503665) 48576533260022579878717058408018608128, degreeTerms% "07407 1;07410 -1;17667 -1;18986 -1;18993 -1;20362 -1;23611 -1;23689 -1;23712 -1;23913 -1;19198 -2;26106 -2;26116 -2;28919 -2;33085 -2;33172 -2;33199 -2;33843 -2;20882 -1;30631 -1;30639 -1;35660 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07410 B08640.173;17667 B08640.222;18986 B08640.176;18993 B08640.207;20362 B08640.177;23611 B08640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;19198 B08640.224;26106 B08640.184;26116 B08640.211;28919 B08640.185;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;19198 B08640.226;26106 B08640.192;26116 B08640.215;28919 B08640.193;33085 B08640.227;33172 B08640.196;33199 B08640.217;33843 B08640.197;20882 B08640.228;30631 B08640.200;30639 B08640.219;35660 B08640.201;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (27493530663838006390765978938811273) 3469752375715898562765504172001329152, degreeTerms% "07407 1;07409 -1;19998 -1;20205 -1;20225 -1;20656 -1;23611 -1;23689 -1;23712 -1;23913 -1;29660 -2;29709 -2;29733 -2;29915 -2;33085 -2;33172 -2;33199 -2;33843 -2;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07409 B08640.173;19998 B08640.230;20205 B08640.178;20225 B08640.208;20656 B08640.179;23611 B08640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;29660 B08640.231;29709 B08640.186;29733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;29660 B08640.232;29709 B08640.194;29733 B08640.216;29915 B08640.195;33085 B08640.227;33172 B08640.196;33199 B08640.217;33843 B08640.197;35676 B08640.233;35708 B08640.202;35719 B08640.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;07408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;29709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;35146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07408 B08640.234;18829 B08640.235;24756 B08640.182;24786 B08640.210;25310 B08640.183;19198 B08640.224;26106 B08640.184;26116 B08640.211;28919 B08640.185;29660 B08640.231;29709 B08640.186;29733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;20806 B08640.236;30485 B08640.198;30492 B08640.218;35146 B08640.199;20882 B08640.228;30631 B08640.200;30639 B08640.219;35660 B08640.201;35676 B08640.233;35708 B08640.202;35719 B08640.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;07408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;29709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;35146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1610817) 16777216, degreeTerms% "01713 1;01723 -1;04327 -1;04455 -1;07727 -1;08082 -1;07725 -1;08080 -1;11124 -1;11534 -1;07789 -1;08114 -1;11131 -1;11541 -1;11129 -1;11539 -1;11795 -1;11890 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01723 B08640.141;04327 B08640.142;04455 B08640.143;07725 B08640.144;08080 B08640.145;07727 B08640.146;08082 B08640.147;11124 B08640.148;11534 B08640.149;07789 B08640.150;08114 B08640.151;11129 B08640.152;11539 B08640.153;11131 B08640.154;11541 B08640.155;11795 B08640.156;11890 B08640.157"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2434507) 67108864, degreeTerms% "01713 1;01719 -1;04369 -1;04455 -1;07832 -1;08082 -1;07830 -1;08080 -1;11205 -1;11534 -1;07849 -1;08114 -1;11212 -1;11541 -1;11210 -1;11539 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01719 B08640.141;04369 B08640.158;04455 B08640.143;07830 B08640.159;08080 B08640.145;07832 B08640.160;08082 B08640.147;11205 B08640.161;11534 B08640.149;07849 B08640.162;08114 B08640.151;11210 B08640.163;11539 B08640.153;11212 B08640.164;11541 B08640.155;11829 B08640.165;11890 B08640.157"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-222367) 4194304, degreeTerms% "01713 1;01715 -1;07417 -1;07727 -1;07832 -1;08082 -1;10935 -1;11124 -1;11205 -1;11534 -1;10942 -1;11131 -1;11212 -1;11541 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01715 B08640.141;07417 B08640.171;07727 B08640.146;07832 B08640.160;08082 B08640.147;10935 B08640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10942 B08640.172;11131 B08640.154;11212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1383093) 67108864, degreeTerms% "01713 1;01716 -1;07415 -1;07725 -1;07830 -1;08080 -1;10935 -1;11124 -1;11205 -1;11534 -1;10940 -1;11129 -1;11210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01716 B08640.141;07415 B08640.166;07725 B08640.144;07830 B08640.159;08080 B08640.145;10935 B08640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10940 B08640.168;11129 B08640.152;11210 B08640.163;11539 B08640.153;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (449821) 67108864, degreeTerms% "01713 1;01714 -1;07446 -1;07789 -1;07849 -1;08114 -1;10942 -1;11131 -1;11212 -1;11541 -1;10940 -1;11129 -1;11210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01714 B08640.141;07446 B08640.237;07789 B08640.150;07849 B08640.162;08114 B08640.151;10940 B08640.168;11129 B08640.152;11210 B08640.163;11539 B08640.153;10942 B08640.172;11131 B08640.154;11212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2142603) 67108864, degreeTerms% "07413 1;07419 -1;17057 -1;17517 -1;18990 -1;20364 -1;20207 -1;20658 -1;23691 -1;23915 -1;24757 -1;25311 -1;26110 -1;28921 -1;29710 -1;29916 -1;33173 -1;33844 -1;24759 -1;25312 -1;26111 -1;28922 -1;29711 -1;29917 -1;33174 -1;33845 -1;30488 -1;35147 -1;30635 -1;35661 -1;35709 -1;35747 -1;35808 -1;35853 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07419 B08640.173;17057 B08640.174;17517 B08640.175;18990 B08640.176;20364 B08640.177;20207 B08640.178;20658 B08640.179;23691 B08640.180;23915 B08640.181;24757 B08640.182;25311 B08640.183;26110 B08640.184;28921 B08640.185;29710 B08640.186;29916 B08640.187;33173 B08640.188;33844 B08640.189;24759 B08640.190;25312 B08640.191;26111 B08640.192;28922 B08640.193;29711 B08640.194;29917 B08640.195;33174 B08640.196;33845 B08640.197;30488 B08640.198;35147 B08640.199;30635 B08640.200;35661 B08640.201;35709 B08640.202;35747 B08640.203;35808 B08640.204;35853 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-431621) 33554432, degreeTerms% "07413 1;07418 -1;17074 -1;17517 -1;18998 -1;20364 -1;20226 -1;20658 -1;23713 -1;23915 -1;24787 -1;25311 -1;26122 -1;28921 -1;29734 -1;29916 -1;33200 -1;33844 -1;24788 -1;25312 -1;26124 -1;28922 -1;29735 -1;29917 -1;33201 -1;33845 -1;30496 -1;35147 -1;30642 -1;35661 -1;35720 -1;35747 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07418 B08640.173;17074 B08640.206;17517 B08640.175;18998 B08640.207;20364 B08640.177;20226 B08640.208;20658 B08640.179;23713 B08640.209;23915 B08640.181;24787 B08640.210;25311 B08640.183;26122 B08640.211;28921 B08640.185;29734 B08640.212;29916 B08640.187;33200 B08640.213;33844 B08640.189;24788 B08640.214;25312 B08640.191;26124 B08640.215;28922 B08640.193;29735 B08640.216;29917 B08640.195;33201 B08640.217;33845 B08640.197;30496 B08640.218;35147 B08640.199;30642 B08640.219;35661 B08640.201;35720 B08640.220;35747 B08640.203;35819 B08640.221;35853 B08640.205"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5674372657570125208882196867587591) 72168616321593328056608810185261056, degreeTerms% "07413 1;07417 -1;17670 -1;18990 -1;18998 -1;20364 -1;23612 -1;23691 -1;23713 -1;23915 -1;19202 -1;26110 -1;26122 -1;28921 -1;33086 -1;33173 -1;33200 -1;33844 -1;19205 -1;26111 -1;26124 -1;28922 -1;33087 -1;33174 -1;33201 -1;33845 -1;20885 -1;30635 -1;30642 -1;35661 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07417 B08640.173;17670 B08640.222;18990 B08640.176;18998 B08640.207;20364 B08640.177;23612 B08640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;19202 B08640.224;26110 B08640.184;26122 B08640.211;28921 B08640.185;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;19205 B08640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1990587215944993484835100786136823011) 13856374333745918986868891555570122752, degreeTerms% "07413 1;07416 -1;19999 -1;20207 -1;20226 -1;20658 -1;23612 -1;23691 -1;23713 -1;23915 -1;29661 -1;29710 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;29662 -1;29711 -1;29735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07416 B08640.173;19999 B08640.230;20207 B08640.178;20226 B08640.208;20658 B08640.179;23612 B08640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;29661 B08640.238;29710 B08640.186;29734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;29662 B08640.232;29711 B08640.194;29735 B08640.216;29917 B08640.195;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (889761) 67108864, degreeTerms% "07413 1;07415 -1;18832 -1;24757 -1;24787 -1;25311 -1;19202 -1;26110 -1;26122 -1;28921 -1;29661 -1;29710 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;20809 -1;30488 -1;30496 -1;35147 -1;20885 -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07415 B08640.173;18832 B08640.235;24757 B08640.182;24787 B08640.210;25311 B08640.183;19202 B08640.224;26110 B08640.184;26122 B08640.211;28921 B08640.185;29661 B08640.238;29710 B08640.186;29734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1766625) 67108864, degreeTerms% "07413 1;07414 -1;18835 -1;24759 -1;24788 -1;25312 -1;19205 -1;26111 -1;26124 -1;28922 -1;29662 -1;29711 -1;29735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;20809 -1;30488 -1;30496 -1;35147 -1;20885 -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07414 B08640.173;18835 B08640.239;24759 B08640.190;24788 B08640.214;25312 B08640.191;19205 B08640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;29662 B08640.232;29711 B08640.194;29735 B08640.216;29917 B08640.195;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;11811 -1;11896 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01735 B08640.240;04339 B08640.142;04460 B08640.143;07733 B08640.144;08088 B08640.145;07803 B08640.146;08120 B08640.147;11138 B08640.148;11548 B08640.149;07803 B08640.150;08120 B08640.151;11138 B08640.152;11548 B08640.153;11184 B08640.154;11584 B08640.155;11811 B08640.156;11896 B08640.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;11811 -1;11896 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3238011) 67108864, degreeTerms% "01730 1;01732 -1;07423 -1;07733 -2;08088 -1;10938 -2;11138 -4;11548 -2;11768 -1;11811 -2;11896 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01732 B08640.141;07423 B08640.166;07733 B08640.144;07733 B08640.159;08088 B08640.145;10938 B08640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10938 B08640.242;11138 B08640.152;11138 B08640.163;11548 B08640.153;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B08640.157"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11811 -2;11896 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01731 B08640.170;07453 B08640.171;07803 B08640.146;07803 B08640.160;08120 B08640.147;10938 B08640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10963 B08640.172;11184 B08640.154;11184 B08640.164;11584 B08640.155;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B08640.157"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11811 -2;11896 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-105378912607421984098598058392686453) 6928187166872959493434445777785061376, degreeTerms% "07420 1;07424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;24760 -2;25313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -1;30633 -1;35662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07424 B08640.244;17059 B08640.174;17518 B08640.175;18987 B08640.176;20365 B08640.177;20208 B08640.178;20659 B08640.179;23692 B08640.180;23916 B08640.181;24760 B08640.182;25313 B08640.183;26107 B08640.184;28923 B08640.185;29712 B08640.186;29918 B08640.187;33175 B08640.188;33846 B08640.189;24760 B08640.190;25313 B08640.191;26107 B08640.192;28923 B08640.193;29712 B08640.194;29918 B08640.195;33175 B08640.196;33846 B08640.197;30486 B08640.198;35148 B08640.199;30633 B08640.200;35662 B08640.201;35710 B08640.202;35748 B08640.203;35809 B08640.204;35854 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1020737) 67108864, degreeTerms% "07420 1;07424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;24760 -2;25313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -1;30633 -1;35662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (24533790496744580331539111980277603) 1154697861145493248905740962964176896, degreeTerms% "07420 1;07423 -1;17668 -1;18987 -2;20365 -1;23613 -1;23692 -2;23916 -1;19199 -2;26107 -4;28923 -2;33088 -2;33175 -4;33846 -2;20883 -1;30633 -2;35662 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07423 B08640.173;17668 B08640.222;18987 B08640.176;18987 B08640.207;20365 B08640.177;23613 B08640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;19199 B08640.224;26107 B08640.184;26107 B08640.211;28923 B08640.185;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;19199 B08640.226;26107 B08640.192;26107 B08640.215;28923 B08640.193;33088 B08640.227;33175 B08640.196;33175 B08640.217;33846 B08640.197;20883 B08640.228;30633 B08640.200;30633 B08640.219;35662 B08640.201;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-189708922198169912237822891632832401) 13856374333745918986868891555570122752, degreeTerms% "07420 1;07422 -1;20000 -1;20208 -2;20659 -1;23613 -1;23692 -2;23916 -1;29663 -2;29712 -4;29918 -2;33088 -2;33175 -4;33846 -2;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07422 B08640.173;20000 B08640.230;20208 B08640.178;20208 B08640.208;20659 B08640.179;23613 B08640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;29663 B08640.231;29712 B08640.186;29712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;29663 B08640.232;29712 B08640.194;29712 B08640.216;29918 B08640.195;33088 B08640.227;33175 B08640.196;33175 B08640.217;33846 B08640.197;35677 B08640.233;35710 B08640.202;35710 B08640.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-489180618627917735675076092637598675) 13856374333745918986868891555570122752, degreeTerms% "07420 1;07421 -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;29918 -1;33088 -1;33175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -1;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07421 B08640.234;18830 B08640.235;24760 B08640.182;24760 B08640.210;25313 B08640.183;19199 B08640.224;26107 B08640.184;26107 B08640.211;28923 B08640.185;29663 B08640.231;29712 B08640.186;29712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;20807 B08640.236;30486 B08640.198;30486 B08640.218;35148 B08640.199;20883 B08640.228;30633 B08640.200;30633 B08640.219;35662 B08640.201;35677 B08640.233;35710 B08640.202;35710 B08640.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2369187) 67108864, degreeTerms% "07420 1;07421 -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;29918 -1;33088 -1;33175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -1;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2851937) 67108864, degreeTerms% "01741 1;01747 -1;04346 -1;04464 -1;07740 -1;08098 -1;07796 -1;08096 -1;11145 -1;11553 -1;07810 -1;08124 -1;11152 -1;11559 -1;11177 -1;11557 -1;11818 -1;11901 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01747 B08640.141;04346 B08640.245;04464 B08640.143;07796 B08640.159;08096 B08640.145;07740 B08640.160;08098 B08640.246;11145 B08640.247;11553 B08640.149;07810 B08640.248;08124 B08640.151;11177 B08640.163;11557 B08640.153;11152 B08640.164;11559 B08640.249;11818 B08640.250;11901 B08640.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-383283) 67108864, degreeTerms% "01741 1;01748 -1;04345 -1;04464 -1;07798 -1;08098 -1;07738 -1;08096 -1;11144 -1;11553 -1;07809 -1;08124 -1;11179 -1;11559 -1;11150 -1;11557 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01748 B08640.251;04345 B08640.142;04464 B08640.143;07738 B08640.144;08096 B08640.145;07798 B08640.146;08098 B08640.246;11144 B08640.148;11553 B08640.149;07809 B08640.150;08124 B08640.151;11150 B08640.152;11557 B08640.153;11179 B08640.154;11559 B08640.249;11817 B08640.156;11901 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3467351) 33554432, degreeTerms% "01741 1;01743 -1;07429 -1;07740 -1;07798 -1;08098 -1;10948 -1;11145 -1;11144 -1;11553 -1;10952 -1;11152 -1;11179 -1;11559 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01743 B08640.141;07429 B08640.252;07798 B08640.146;07740 B08640.160;08098 B08640.246;10948 B08640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10952 B08640.253;11179 B08640.154;11152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-218409) 67108864, degreeTerms% "01741 1;01744 -1;07427 -1;07796 -1;07738 -1;08096 -1;10948 -1;11145 -1;11144 -1;11553 -1;10950 -1;11177 -1;11150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01744 B08640.141;07427 B08640.166;07738 B08640.144;07796 B08640.159;08096 B08640.145;10948 B08640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10950 B08640.168;11150 B08640.152;11177 B08640.163;11557 B08640.153;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910453) 67108864, degreeTerms% "01741 1;01742 -1;07458 -1;07810 -1;07809 -1;08124 -1;10952 -1;11152 -1;11179 -1;11559 -1;10950 -1;11177 -1;11150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01742 B08640.141;07458 B08640.237;07809 B08640.150;07810 B08640.248;08124 B08640.151;10950 B08640.168;11150 B08640.152;11177 B08640.163;11557 B08640.153;10952 B08640.253;11179 B08640.154;11152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (984411778329532011585746360687) 10141204801825835211973625643008, degreeTerms% "07425 1;07431 -1;17060 -1;17519 -1;18992 -1;20367 -1;20209 -1;20661 -1;23693 -1;23918 -1;24761 -1;25314 -1;26113 -1;28925 -1;29713 -1;29919 -1;33176 -1;33847 -1;24762 -1;25315 -1;26115 -1;28926 -1;29714 -1;29920 -1;33177 -1;33848 -1;30490 -1;35149 -1;30637 -1;35663 -1;35711 -1;35749 -1;35810 -1;35855 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07431 B08640.173;17060 B08640.174;17519 B08640.175;18992 B08640.176;20367 B08640.177;20209 B08640.178;20661 B08640.179;23693 B08640.180;23918 B08640.181;24761 B08640.182;25314 B08640.183;26113 B08640.184;28925 B08640.185;29713 B08640.186;29919 B08640.187;33176 B08640.188;33847 B08640.189;24762 B08640.190;25315 B08640.191;26115 B08640.192;28926 B08640.193;29714 B08640.194;29920 B08640.195;33177 B08640.196;33848 B08640.197;30490 B08640.198;35149 B08640.199;30637 B08640.200;35663 B08640.201;35711 B08640.202;35749 B08640.203;35810 B08640.204;35855 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6872231) 67108864, degreeTerms% "07425 1;07430 -1;17065 -1;17519 -1;18996 -1;20367 -1;20220 -1;20661 -1;23706 -1;23918 -1;24768 -1;25314 -1;26119 -1;28925 -1;29720 -1;29919 -1;33184 -1;33847 -1;24781 -1;25315 -1;26120 -1;28926 -1;29727 -1;29920 -1;33192 -1;33848 -1;30494 -1;35149 -1;30641 -1;35663 -1;35715 -1;35749 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07430 B08640.173;17065 B08640.206;17519 B08640.175;18996 B08640.207;20367 B08640.177;20220 B08640.208;20661 B08640.179;23706 B08640.209;23918 B08640.181;24768 B08640.210;25314 B08640.183;26119 B08640.211;28925 B08640.185;29720 B08640.212;29919 B08640.187;33184 B08640.213;33847 B08640.189;24781 B08640.214;25315 B08640.191;26120 B08640.215;28926 B08640.193;29727 B08640.216;29920 B08640.195;33192 B08640.217;33848 B08640.197;30494 B08640.218;35149 B08640.199;30641 B08640.219;35663 B08640.201;35715 B08640.220;35749 B08640.203;35814 B08640.221;35855 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13909001884941460301936767578889) 141976867225561692967630759002112, degreeTerms% "07425 1;07429 -1;17671 -1;18992 -1;18996 -1;20367 -1;23614 -1;23693 -1;23706 -1;23918 -1;19203 -1;26113 -1;26119 -1;28925 -1;33089 -1;33176 -1;33184 -1;33847 -1;19206 -1;26115 -1;26120 -1;28926 -1;33090 -1;33177 -1;33192 -1;33848 -1;20886 -1;30637 -1;30641 -1;35663 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07429 B08640.173;17671 B08640.222;18992 B08640.176;18996 B08640.207;20367 B08640.177;23614 B08640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;19203 B08640.224;26113 B08640.184;26119 B08640.211;28925 B08640.185;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;19206 B08640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (77116835560605828755290873237) 10141204801825835211973625643008, degreeTerms% "07425 1;07428 -1;20001 -1;20209 -1;20220 -1;20661 -1;23614 -1;23693 -1;23706 -1;23918 -1;29664 -1;29713 -1;29720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;29665 -1;29714 -1;29727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07428 B08640.173;20001 B08640.230;20209 B08640.178;20220 B08640.208;20661 B08640.179;23614 B08640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;29664 B08640.231;29713 B08640.186;29720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;29665 B08640.232;29714 B08640.194;29727 B08640.216;29920 B08640.195;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674043) 8388608, degreeTerms% "07425 1;07427 -1;18833 -1;24761 -1;24768 -1;25314 -1;19203 -1;26113 -1;26119 -1;28925 -1;29664 -1;29713 -1;29720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07427 B08640.173;18833 B08640.235;24761 B08640.182;24768 B08640.210;25314 B08640.183;19203 B08640.224;26113 B08640.184;26119 B08640.211;28925 B08640.185;29664 B08640.231;29713 B08640.186;29720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (872619) 67108864, degreeTerms% "07425 1;07426 -1;18836 -1;24762 -1;24781 -1;25315 -1;19206 -1;26115 -1;26120 -1;28926 -1;29665 -1;29714 -1;29727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07426 B08640.173;18836 B08640.239;24762 B08640.190;24781 B08640.214;25315 B08640.191;19206 B08640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;29665 B08640.232;29714 B08640.194;29727 B08640.216;29920 B08640.195;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (68506812525724035623437066355) 1267650600228229401496703205376, degreeTerms% "07432 1;07437 -1;17061 -1;17520 -1;18989 -1;20369 -1;20210 -1;20662 -1;23695 -1;23920 -1;24763 -2;25316 -2;26109 -2;28928 -2;29717 -2;29923 -2;33181 -2;33852 -2;30487 -1;35151 -1;30634 -1;35664 -1;35712 -1;35750 -1;35811 -1;35856 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07437 B08640.173;17061 B08640.174;17520 B08640.175;18989 B08640.176;20369 B08640.177;20210 B08640.178;20662 B08640.179;23695 B08640.180;23920 B08640.181;24763 B08640.182;25316 B08640.183;26109 B08640.184;28928 B08640.185;29717 B08640.186;29923 B08640.187;33181 B08640.188;33852 B08640.189;24763 B08640.190;25316 B08640.191;26109 B08640.192;28928 B08640.193;29717 B08640.194;29923 B08640.195;33181 B08640.196;33852 B08640.197;30487 B08640.198;35151 B08640.199;30634 B08640.200;35664 B08640.201;35712 B08640.202;35750 B08640.203;35811 B08640.204;35856 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-205123) 33554432, degreeTerms% "07432 1;07436 -1;17075 -1;17520 -1;18995 -1;20369 -1;20227 -1;20662 -1;23715 -1;23920 -1;24789 -2;25316 -2;26118 -2;28928 -2;29738 -2;29923 -2;33205 -2;33852 -2;30493 -1;35151 -1;30640 -1;35664 -1;35721 -1;35750 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07436 B08640.173;17075 B08640.206;17520 B08640.175;18995 B08640.207;20369 B08640.177;20227 B08640.208;20662 B08640.179;23715 B08640.209;23920 B08640.181;24789 B08640.210;25316 B08640.183;26118 B08640.211;28928 B08640.185;29738 B08640.212;29923 B08640.187;33205 B08640.213;33852 B08640.189;24789 B08640.214;25316 B08640.191;26118 B08640.215;28928 B08640.193;29738 B08640.216;29923 B08640.195;33205 B08640.217;33852 B08640.197;30493 B08640.218;35151 B08640.199;30640 B08640.219;35664 B08640.201;35721 B08640.220;35750 B08640.203;35820 B08640.221;35856 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1403427) 67108864, degreeTerms% "07432 1;07435 -1;17669 -1;18989 -1;18995 -1;20369 -1;23615 -1;23695 -1;23715 -1;23920 -1;19201 -2;26109 -2;26118 -2;28928 -2;33094 -2;33181 -2;33205 -2;33852 -2;20884 -1;30634 -1;30640 -1;35664 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07435 B08640.173;17669 B08640.222;18989 B08640.176;18995 B08640.207;20369 B08640.177;23615 B08640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;19201 B08640.224;26109 B08640.184;26118 B08640.211;28928 B08640.185;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;19201 B08640.226;26109 B08640.192;26118 B08640.215;28928 B08640.193;33094 B08640.227;33181 B08640.196;33205 B08640.217;33852 B08640.197;20884 B08640.228;30634 B08640.200;30640 B08640.219;35664 B08640.201;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (112697) 8388608, degreeTerms% "07432 1;07434 -1;20002 -1;20210 -1;20227 -1;20662 -1;23615 -1;23695 -1;23715 -1;23920 -1;29668 -2;29717 -2;29738 -2;29923 -2;33094 -2;33181 -2;33205 -2;33852 -2;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07434 B08640.173;20002 B08640.230;20210 B08640.178;20227 B08640.208;20662 B08640.179;23615 B08640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;29668 B08640.231;29717 B08640.186;29738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;29668 B08640.232;29717 B08640.194;29738 B08640.216;29923 B08640.195;33094 B08640.227;33181 B08640.196;33205 B08640.217;33852 B08640.197;35672 B08640.233;35712 B08640.202;35721 B08640.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (282218079806500231617979897535170117) 13856374333745918986868891555570122752, degreeTerms% "07432 1;07433 -1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;29668 -1;29717 -1;29738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -1;30493 -1;35151 -1;20884 -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07433 B08640.234;18831 B08640.235;24763 B08640.182;24789 B08640.210;25316 B08640.183;19201 B08640.224;26109 B08640.184;26118 B08640.211;28928 B08640.185;29668 B08640.231;29717 B08640.186;29738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;20808 B08640.236;30487 B08640.198;30493 B08640.218;35151 B08640.199;20884 B08640.228;30634 B08640.200;30640 B08640.219;35664 B08640.201;35672 B08640.233;35712 B08640.202;35721 B08640.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (1366833) 67108864, degreeTerms% "07432 1;07433 -1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;29668 -1;29717 -1;29738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -1;30493 -1;35151 -1;20884 -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2310741) 67108864, degreeTerms% "01695 1;01706 -1;04320 -1;04449 -1;07785 -1;08110 -1;07712 -1;08068 -1;11117 -1;11527 -1;07782 -1;08108 -1;11172 -1;11579 -1;11116 -1;11526 -1;11788 -1;11883 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01706 B08640.141;04320 B08640.142;04449 B08640.254;07712 B08640.144;08068 B08640.145;07782 B08640.146;08108 B08640.147;11116 B08640.148;11526 B08640.149;07785 B08640.150;08110 B08640.255;11117 B08640.152;11527 B08640.153;11172 B08640.154;11579 B08640.155;11788 B08640.156;11883 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1926433) 67108864, degreeTerms% "01695 1;01702 -1;04362 -1;04449 -1;07845 -1;08110 -1;07823 -1;08068 -1;11198 -1;11527 -1;07842 -1;08108 -1;11232 -1;11579 -1;11197 -1;11526 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01702 B08640.141;04362 B08640.158;04449 B08640.254;07823 B08640.159;08068 B08640.145;07842 B08640.160;08108 B08640.147;11197 B08640.161;11526 B08640.149;07845 B08640.162;08110 B08640.255;11198 B08640.163;11527 B08640.153;11232 B08640.164;11579 B08640.155;11823 B08640.165;11883 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-884275) 33554432, degreeTerms% "01695 1;01696 -1;07442 -1;07785 -1;07845 -1;08110 -1;10931 -1;11117 -1;11198 -1;11527 -1;10958 -1;11172 -1;11232 -1;11579 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01696 B08640.141;07442 B08640.237;07785 B08640.150;07845 B08640.162;08110 B08640.255;10931 B08640.168;11117 B08640.152;11198 B08640.163;11527 B08640.153;10958 B08640.172;11172 B08640.154;11232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1037711) 33554432, degreeTerms% "01695 1;01699 -1;07408 -1;07712 -1;07823 -1;08068 -1;10931 -1;11117 -1;11198 -1;11527 -1;10930 -1;11116 -1;11197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01699 B08640.141;07408 B08640.166;07712 B08640.144;07823 B08640.159;08068 B08640.145;10930 B08640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10931 B08640.168;11117 B08640.152;11198 B08640.163;11527 B08640.153;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2021793) 67108864, degreeTerms% "01695 1;01697 -1;07439 -1;07782 -1;07842 -1;08108 -1;10958 -1;11172 -1;11232 -1;11579 -1;10930 -1;11116 -1;11197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01697 B08640.141;07439 B08640.171;07782 B08640.146;07842 B08640.160;08108 B08640.147;10930 B08640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10958 B08640.172;11172 B08640.154;11232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1007293) 16777216, degreeTerms% "07438 1;07444 -1;17062 -1;17521 -1;19008 -1;20376 -1;20218 -1;20664 -1;23704 -1;23922 -1;24765 -1;25318 -1;26140 -1;28939 -1;29718 -1;29924 -1;33182 -1;33853 -1;24780 -1;25326 -1;26146 -1;28946 -1;29726 -1;29931 -1;33191 -1;33861 -1;30503 -1;35152 -1;30648 -1;35665 -1;35713 -1;35751 -1;35812 -1;35857 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07444 B08640.173;17062 B08640.174;17521 B08640.175;19008 B08640.176;20376 B08640.177;20218 B08640.178;20664 B08640.179;23704 B08640.180;23922 B08640.181;24765 B08640.182;25318 B08640.183;26140 B08640.184;28939 B08640.185;29718 B08640.186;29924 B08640.187;33182 B08640.188;33853 B08640.189;24780 B08640.190;25326 B08640.191;26146 B08640.192;28946 B08640.193;29726 B08640.194;29931 B08640.195;33191 B08640.196;33861 B08640.197;30503 B08640.198;35152 B08640.199;30648 B08640.200;35665 B08640.201;35713 B08640.202;35751 B08640.203;35812 B08640.204;35857 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1863759) 33554432, degreeTerms% "07438 1;07443 -1;17076 -1;17521 -1;19015 -1;20376 -1;20229 -1;20664 -1;23717 -1;23922 -1;24791 -1;25318 -1;26155 -1;28939 -1;29739 -1;29924 -1;33206 -1;33853 -1;24795 -1;25326 -1;26160 -1;28946 -1;29744 -1;29931 -1;33212 -1;33861 -1;30515 -1;35152 -1;30655 -1;35665 -1;35722 -1;35751 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07443 B08640.173;17076 B08640.206;17521 B08640.175;19015 B08640.207;20376 B08640.177;20229 B08640.208;20664 B08640.179;23717 B08640.209;23922 B08640.181;24791 B08640.210;25318 B08640.183;26155 B08640.211;28939 B08640.185;29739 B08640.212;29924 B08640.187;33206 B08640.213;33853 B08640.189;24795 B08640.214;25326 B08640.191;26160 B08640.215;28946 B08640.193;29744 B08640.216;29931 B08640.195;33212 B08640.217;33861 B08640.197;30515 B08640.218;35152 B08640.199;30655 B08640.219;35665 B08640.201;35722 B08640.220;35751 B08640.203;35821 B08640.221;35857 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-443225545221593910794897971582530085) 6072066657502822484839632301002326016, degreeTerms% "07438 1;07442 -1;17675 -1;19008 -1;19015 -1;20376 -1;23617 -1;23704 -1;23717 -1;23922 -1;19216 -1;26140 -1;26155 -1;28939 -1;33095 -1;33182 -1;33206 -1;33853 -1;19223 -1;26146 -1;26160 -1;28946 -1;33103 -1;33191 -1;33212 -1;33861 -1;20889 -1;30648 -1;30655 -1;35665 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07442 B08640.173;17675 B08640.222;19008 B08640.176;19015 B08640.207;20376 B08640.177;23617 B08640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;19216 B08640.224;26140 B08640.184;26155 B08640.211;28939 B08640.185;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;19223 B08640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-15735330323211404055494667696280049) 4048044438335214989893088200668217344, degreeTerms% "07438 1;07441 -1;20004 -1;20218 -1;20229 -1;20664 -1;23617 -1;23704 -1;23717 -1;23922 -1;29660 -1;29718 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;29669 -1;29726 -1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07441 B08640.173;20004 B08640.230;20218 B08640.178;20229 B08640.208;20664 B08640.179;23617 B08640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;29660 B08640.238;29718 B08640.186;29739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;29669 B08640.257;29726 B08640.194;29744 B08640.216;29931 B08640.195;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (704679) 8388608, degreeTerms% "07438 1;07440 -1;18829 -1;24765 -1;24791 -1;25318 -1;19216 -1;26140 -1;26155 -1;28939 -1;29660 -1;29718 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;20815 -1;30503 -1;30515 -1;35152 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07440 B08640.173;18829 B08640.259;24765 B08640.182;24791 B08640.210;25318 B08640.183;19216 B08640.224;26140 B08640.184;26155 B08640.211;28939 B08640.185;29660 B08640.238;29718 B08640.186;29739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1183657) 67108864, degreeTerms% "07438 1;07439 -1;18840 -1;24780 -1;24795 -1;25326 -1;19223 -1;26146 -1;26160 -1;28946 -1;29669 -1;29726 -1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;20815 -1;30503 -1;30515 -1;35152 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07439 B08640.173;18840 B08640.239;24780 B08640.190;24795 B08640.214;25326 B08640.191;19223 B08640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;29669 B08640.257;29726 B08640.194;29744 B08640.216;29931 B08640.195;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3788089) 67108864, degreeTerms% "01711 1;01722 -1;04326 -1;04454 -1;07791 -1;08115 -1;07724 -2;08079 -2;11130 -2;11540 -2;11123 -1;11533 -1;11794 -1;11889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01722 B08640.141;04326 B08640.142;04454 B08640.254;07724 B08640.144;08079 B08640.145;07724 B08640.146;08079 B08640.147;11123 B08640.148;11533 B08640.149;07791 B08640.150;08115 B08640.255;11130 B08640.152;11540 B08640.153;11130 B08640.154;11540 B08640.155;11794 B08640.156;11889 B08640.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08816
end
end
