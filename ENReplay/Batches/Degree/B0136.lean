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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927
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

@[expose] public section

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
