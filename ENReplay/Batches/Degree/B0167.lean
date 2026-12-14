module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10560
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P022
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3948765) 33554432, degreeTerms% "08873 1;08878 -1;18183 -1;19597 -1;20087 -1;20989 -1;24831 -1;26830 -1;28229 -1;30817 -1;26575 -1;27042 -1;30926 -1;31078 -1;34875 -1;36853 -1;37913 -1;37974 -1;27670 -1;32304 -1;29794 -1;33271 -1;35020 -1;38210 -1;37171 -1;38785 -1;38829 -1;38872 -1;39027 -1;39118 -1;39340 -1;39431 -1;39691 -1;39796 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08878 B10560.0;18183 B10560.33;19597 B10560.2;20087 B10560.34;20989 B10560.4;24831 B10560.35;26830 B10560.6;28229 B10560.36;30817 B10560.8;26575 B10560.37;27042 B10560.123;30926 B10560.38;31078 B10560.12;34875 B10560.39;36853 B10560.14;37913 B10560.40;37974 B10560.16;27670 B10560.41;32304 B10560.18;29794 B10560.42;33271 B10560.20;35020 B10560.43;38210 B10560.22;37171 B10560.44;38785 B10560.24;38829 B10560.45;38872 B10560.26;39027 B10560.46;39118 B10560.28;39340 B10560.47;39431 B10560.30;39691 B10560.48;39796 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4225957) 33554432, degreeTerms% "08873 1;08877 -1;18528 -1;19649 -1;20087 -1;20989 -1;26449 -1;26888 -1;28229 -1;30817 -1;26760 -1;27109 -1;30926 -1;31078 -1;36802 -1;36899 -1;37913 -1;37974 -1;28493 -1;32667 -1;29794 -1;33271 -1;37074 -1;38738 -1;37171 -1;38785 -1;38910 -1;38953 -1;39027 -1;39118 -1;39509 -1;39600 -1;39691 -1;39796 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08877 B10560.0;18528 B10560.49;19649 B10560.3;20087 B10560.34;20989 B10560.4;26449 B10560.50;26888 B10560.7;28229 B10560.36;30817 B10560.8;26760 B10560.51;27109 B10560.11;30926 B10560.38;31078 B10560.12;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B10560.16;28493 B10560.53;32667 B10560.19;29794 B10560.42;33271 B10560.20;37074 B10560.54;38738 B10560.23;37171 B10560.44;38785 B10560.24;38910 B10560.55;38953 B10560.27;39027 B10560.46;39118 B10560.28;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3352769) 33554432, degreeTerms% "08873 1;08876 -1;21880 -1;22797 -1;24831 -1;26830 -1;26449 -1;26888 -1;28229 -1;30817 -1;28156 -1;30566 -1;34875 -1;36853 -1;36802 -1;36899 -1;37913 -1;37974 -1;32226 -1;38171 -1;35020 -1;38210 -1;37074 -1;38738 -1;37171 -1;38785 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;39600 -1;39691 -1;39796 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08876 B10560.0;21880 B10560.57;22797 B10560.5;24831 B10560.35;26830 B10560.6;26449 B10560.50;26888 B10560.7;28229 B10560.36;30817 B10560.8;28156 B10560.58;30566 B10560.13;34875 B10560.39;36853 B10560.14;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B10560.16;32226 B10560.59;38171 B10560.100;35020 B10560.43;38210 B10560.22;37074 B10560.54;38738 B10560.23;37171 B10560.44;38785 B10560.24;39184 B10560.60;39262 B10560.29;39340 B10560.47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3912769) 33554432, degreeTerms% "08873 1;08875 -1;22530 -1;22994 -1;26575 -1;27042 -1;26760 -1;27109 -1;30926 -1;31078 -1;28156 -1;30566 -1;34875 -1;36853 -1;36802 -1;36899 -1;37913 -1;37974 -1;38265 -1;38346 -1;38829 -1;38872 -1;38910 -1;38953 -1;39027 -1;39118 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;39600 -1;39691 -1;39796 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08875 B10560.0;22530 B10560.65;22994 B10560.9;26575 B10560.37;27042 B10560.123;26760 B10560.51;27109 B10560.11;30926 B10560.38;31078 B10560.12;28156 B10560.58;30566 B10560.13;34875 B10560.39;36853 B10560.14;36802 B10560.52;36899 B10560.15;37913 B10560.40;37974 B10560.16;38265 B10560.66;38346 B10560.25;38829 B10560.45;38872 B10560.26;38910 B10560.55;38953 B10560.27;39027 B10560.46;39118 B10560.28;39184 B10560.60;39262 B10560.29;39340 B10560.47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-23255767) 67108864, degreeTerms% "08873 1;08874 -1;26533 -1;32107 -1;27670 -1;32304 -1;28493 -1;32667 -1;29794 -1;33271 -1;32226 -1;38171 -1;35020 -1;38210 -1;37074 -1;38738 -1;37171 -1;38785 -1;38265 -1;38346 -1;38829 -1;38872 -1;38910 -1;38953 -1;39027 -1;39118 -1;39184 -1;39262 -1;39340 -1;39431 -1;39509 -1;39600 -1;39691 -1;39796 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08874 B10560.0;26533 B10560.63;32107 B10560.17;27670 B10560.41;32304 B10560.18;28493 B10560.53;32667 B10560.19;29794 B10560.42;33271 B10560.20;32226 B10560.59;38171 B10560.100;35020 B10560.43;38210 B10560.22;37074 B10560.54;38738 B10560.23;37171 B10560.44;38785 B10560.24;38265 B10560.66;38346 B10560.25;38829 B10560.45;38872 B10560.26;38910 B10560.55;38953 B10560.27;39027 B10560.46;39118 B10560.28;39184 B10560.60;39262 B10560.29;39340 B10560.47;39431 B10560.30;39509 B10560.56;39600 B10560.31;39691 B10560.48;39796 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2320825) 67108864, degreeTerms% "03001 1;03002 -1;08886 -1;10176 -1;10604 -1;11411 -1;12720 -1;13302 -1;13778 -1;14224 -1;13470 -1;14619 -1;14798 -1;15036 -1;14774 -1;15010 -1;15234 -1;15396 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03002 B10560.67;08886 B10560.98;10176 B10560.117;12720 B10560.94;13302 B10560.104;10604 B10560.97;11411 B10560.90;13778 B10560.95;14224 B10560.91;13470 B10560.76;14619 B10560.128;14774 B10560.78;15010 B10560.79;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-48993) 2097152, degreeTerms% "03001 1;03016 -1;05775 -1;10176 -1;08004 -1;11411 -1;07976 -1;13302 -1;10866 -1;14224 -1;10086 -1;14619 -1;13268 -1;15036 -1;11334 -1;15010 -1;14203 -1;15396 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03016 B10560.67;05775 B10560.84;07976 B10560.106;08004 B10560.107;10866 B10560.87;10086 B10560.125;11334 B10560.71;13268 B10560.108;14203 B10560.75;10176 B10560.117;13302 B10560.104;11411 B10560.90;14224 B10560.91;14619 B10560.128;15010 B10560.79;15036 B10560.105;15396 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-384859) 16777216, degreeTerms% "03001 1;03007 -1;06539 -1;10604 -1;08004 -1;11411 -1;10272 -1;13778 -1;10866 -1;14224 -1;12616 -1;14798 -1;13268 -1;15036 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03007 B10560.67;06539 B10560.96;08004 B10560.107;10272 B10560.93;10866 B10560.87;12616 B10560.130;13268 B10560.108;13756 B10560.74;14203 B10560.75;10604 B10560.97;11411 B10560.90;13778 B10560.95;14224 B10560.91;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-483303) 33554432, degreeTerms% "03001 1;03011 -1;06629 -1;12720 -1;07976 -1;13302 -1;10272 -1;13778 -1;10866 -1;14224 -1;10643 -1;14774 -1;11334 -1;15010 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03011 B10560.67;06629 B10560.92;07976 B10560.106;10272 B10560.93;10866 B10560.87;10643 B10560.70;11334 B10560.71;13756 B10560.74;14203 B10560.75;12720 B10560.94;13302 B10560.104;13778 B10560.95;14224 B10560.91;14774 B10560.78;15010 B10560.79;15234 B10560.82;15396 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3355663) 67108864, degreeTerms% "03001 1;03004 -1;08665 -1;13470 -1;10086 -1;14619 -1;12616 -1;14798 -1;13268 -1;15036 -1;10643 -1;14774 -1;11334 -1;15010 -1;13756 -1;15234 -1;14203 -1;15396 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03004 B10560.67;08665 B10560.68;10086 B10560.125;10643 B10560.70;11334 B10560.71;12616 B10560.130;13268 B10560.108;13756 B10560.74;14203 B10560.75;13470 B10560.76;14619 B10560.128;14774 B10560.78;15010 B10560.79;14798 B10560.129;15036 B10560.105;15234 B10560.82;15396 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1151789) 67108864, degreeTerms% "08880 1;08886 -1;17819 -1;19598 -1;19653 -1;20990 -1;22807 -1;26831 -1;26897 -1;30818 -1;22990 -1;27040 -1;27100 -1;31077 -1;30576 -1;36855 -1;36902 -1;37975 -1;32108 -1;32305 -1;32675 -1;33272 -1;38172 -1;38211 -1;38744 -1;38786 -1;38345 -1;38871 -1;38950 -1;39119 -1;39263 -1;39432 -1;39601 -1;39797 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08886 B10560.0;17819 B10560.1;19598 B10560.2;19653 B10560.3;20990 B10560.4;22807 B10560.5;26831 B10560.6;26897 B10560.7;30818 B10560.8;22990 B10560.9;27040 B10560.123;27100 B10560.11;31077 B10560.12;30576 B10560.13;36855 B10560.14;36902 B10560.15;37975 B10560.16;32108 B10560.17;32305 B10560.18;32675 B10560.19;33272 B10560.20;38172 B10560.100;38211 B10560.22;38744 B10560.23;38786 B10560.24;38345 B10560.25;38871 B10560.26;38950 B10560.27;39119 B10560.28;39263 B10560.29;39432 B10560.30;39601 B10560.31;39797 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1456227) 67108864, degreeTerms% "08880 1;08885 -1;18184 -1;19598 -1;20088 -1;20990 -1;24834 -1;26831 -1;28231 -1;30818 -1;26573 -1;27040 -1;30924 -1;31077 -1;34876 -1;36855 -1;37914 -1;37975 -1;27671 -1;32305 -1;29795 -1;33272 -1;35023 -1;38211 -1;37172 -1;38786 -1;38828 -1;38871 -1;39028 -1;39119 -1;39341 -1;39432 -1;39692 -1;39797 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08885 B10560.0;18184 B10560.33;19598 B10560.2;20088 B10560.34;20990 B10560.4;24834 B10560.35;26831 B10560.6;28231 B10560.36;30818 B10560.8;26573 B10560.37;27040 B10560.123;30924 B10560.38;31077 B10560.12;34876 B10560.39;36855 B10560.14;37914 B10560.40;37975 B10560.16;27671 B10560.41;32305 B10560.18;29795 B10560.42;33272 B10560.20;35023 B10560.43;38211 B10560.22;37172 B10560.44;38786 B10560.24;38828 B10560.45;38871 B10560.26;39028 B10560.46;39119 B10560.28;39341 B10560.47;39432 B10560.30;39692 B10560.48;39797 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4181) 524288, degreeTerms% "08880 1;08884 -1;18535 -1;19653 -1;20088 -1;20990 -1;26454 -1;26897 -1;28231 -1;30818 -1;26749 -1;27100 -1;30924 -1;31077 -1;36808 -1;36902 -1;37914 -1;37975 -1;28508 -1;32675 -1;29795 -1;33272 -1;37080 -1;38744 -1;37172 -1;38786 -1;38907 -1;38950 -1;39028 -1;39119 -1;39510 -1;39601 -1;39692 -1;39797 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08884 B10560.0;18535 B10560.49;19653 B10560.3;20088 B10560.34;20990 B10560.4;26454 B10560.50;26897 B10560.7;28231 B10560.36;30818 B10560.8;26749 B10560.51;27100 B10560.11;30924 B10560.38;31077 B10560.12;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B10560.16;28508 B10560.53;32675 B10560.19;29795 B10560.42;33272 B10560.20;37080 B10560.103;38744 B10560.23;37172 B10560.44;38786 B10560.24;38907 B10560.55;38950 B10560.27;39028 B10560.46;39119 B10560.28;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-235203) 33554432, degreeTerms% "08880 1;08883 -1;21901 -1;22807 -1;24834 -1;26831 -1;26454 -1;26897 -1;28231 -1;30818 -1;28170 -1;30576 -1;34876 -1;36855 -1;36808 -1;36902 -1;37914 -1;37975 -1;32261 -1;38172 -1;35023 -1;38211 -1;37080 -1;38744 -1;37172 -1;38786 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;39601 -1;39692 -1;39797 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08883 B10560.0;21901 B10560.57;22807 B10560.5;24834 B10560.35;26831 B10560.6;26454 B10560.50;26897 B10560.7;28231 B10560.36;30818 B10560.8;28170 B10560.58;30576 B10560.13;34876 B10560.39;36855 B10560.14;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B10560.16;32261 B10560.59;38172 B10560.100;35023 B10560.43;38211 B10560.22;37080 B10560.103;38744 B10560.23;37172 B10560.44;38786 B10560.24;39185 B10560.60;39263 B10560.29;39341 B10560.47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-335813) 33554432, degreeTerms% "08880 1;08882 -1;22523 -1;22990 -1;26573 -1;27040 -1;26749 -1;27100 -1;30924 -1;31077 -1;28170 -1;30576 -1;34876 -1;36855 -1;36808 -1;36902 -1;37914 -1;37975 -1;38257 -1;38345 -1;38828 -1;38871 -1;38907 -1;38950 -1;39028 -1;39119 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;39601 -1;39692 -1;39797 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08882 B10560.0;22523 B10560.65;22990 B10560.9;26573 B10560.37;27040 B10560.123;26749 B10560.51;27100 B10560.11;30924 B10560.38;31077 B10560.12;28170 B10560.58;30576 B10560.13;34876 B10560.39;36855 B10560.14;36808 B10560.52;36902 B10560.15;37914 B10560.40;37975 B10560.16;38257 B10560.66;38345 B10560.25;38828 B10560.45;38871 B10560.26;38907 B10560.55;38950 B10560.27;39028 B10560.46;39119 B10560.28;39185 B10560.60;39263 B10560.29;39341 B10560.47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (71697) 16777216, degreeTerms% "08880 1;08881 -1;26534 -1;32108 -1;27671 -1;32305 -1;28508 -1;32675 -1;29795 -1;33272 -1;32261 -1;38172 -1;35023 -1;38211 -1;37080 -1;38744 -1;37172 -1;38786 -1;38257 -1;38345 -1;38828 -1;38871 -1;38907 -1;38950 -1;39028 -1;39119 -1;39185 -1;39263 -1;39341 -1;39432 -1;39510 -1;39601 -1;39692 -1;39797 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08881 B10560.0;26534 B10560.63;32108 B10560.17;27671 B10560.41;32305 B10560.18;28508 B10560.53;32675 B10560.19;29795 B10560.42;33272 B10560.20;32261 B10560.59;38172 B10560.100;35023 B10560.43;38211 B10560.22;37080 B10560.103;38744 B10560.23;37172 B10560.44;38786 B10560.24;38257 B10560.66;38345 B10560.25;38828 B10560.45;38871 B10560.26;38907 B10560.55;38950 B10560.27;39028 B10560.46;39119 B10560.28;39185 B10560.60;39263 B10560.29;39341 B10560.47;39432 B10560.30;39510 B10560.56;39601 B10560.31;39692 B10560.48;39797 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31935) 4194304, degreeTerms% "03022 1;03023 -1;08893 -1;10182 -1;10478 -1;11425 -1;12676 -1;13321 -1;13664 -1;14243 -1;13622 -1;14635 -1;14830 -1;15072 -1;14828 -1;15070 -1;15241 -1;15403 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03023 B10560.67;08893 B10560.98;10182 B10560.88;12676 B10560.121;13321 B10560.104;10478 B10560.97;11425 B10560.90;13664 B10560.126;14243 B10560.91;13622 B10560.76;14635 B10560.77;14828 B10560.119;15070 B10560.79;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-375607) 33554432, degreeTerms% "03022 1;03031 -1;05799 -1;10182 -1;08024 -1;11425 -1;08023 -1;13321 -1;10873 -1;14243 -1;10179 -1;14635 -1;13320 -1;15072 -1;11422 -1;15070 -1;14242 -1;15403 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03031 B10560.67;05799 B10560.84;08023 B10560.106;08024 B10560.107;10873 B10560.87;10179 B10560.69;11422 B10560.71;13320 B10560.108;14242 B10560.75;10182 B10560.88;13321 B10560.104;11425 B10560.90;14243 B10560.91;14635 B10560.77;15070 B10560.79;15072 B10560.105;15403 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-166229) 16777216, degreeTerms% "03022 1;03026 -1;06462 -1;10478 -1;08024 -1;11425 -1;10218 -1;13664 -1;10873 -1;14243 -1;12673 -1;14830 -1;13320 -1;15072 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03026 B10560.67;06462 B10560.96;08024 B10560.107;10218 B10560.127;10873 B10560.87;12673 B10560.130;13320 B10560.108;13662 B10560.118;14242 B10560.75;10478 B10560.97;11425 B10560.90;13664 B10560.126;14243 B10560.91;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-158435) 67108864, degreeTerms% "03022 1;03027 -1;06461 -1;12676 -1;08023 -1;13321 -1;10218 -1;13664 -1;10873 -1;14243 -1;10475 -1;14828 -1;11422 -1;15070 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03027 B10560.109;06461 B10560.92;08023 B10560.106;10218 B10560.127;10873 B10560.87;10475 B10560.70;11422 B10560.71;13662 B10560.118;14242 B10560.75;12676 B10560.121;13321 B10560.104;13664 B10560.126;14243 B10560.91;14828 B10560.119;15070 B10560.79;15241 B10560.82;15403 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-401441) 33554432, degreeTerms% "03022 1;03024 -1;08889 -1;13622 -1;10179 -1;14635 -1;12673 -1;14830 -1;13320 -1;15072 -1;10475 -1;14828 -1;11422 -1;15070 -1;13662 -1;15241 -1;14242 -1;15403 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03024 B10560.109;08889 B10560.68;10179 B10560.69;10475 B10560.70;11422 B10560.71;12673 B10560.130;13320 B10560.108;13662 B10560.118;14242 B10560.75;13622 B10560.76;14635 B10560.77;14828 B10560.119;15070 B10560.79;14830 B10560.129;15072 B10560.105;15241 B10560.82;15403 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45177) 8388608, degreeTerms% "08887 1;08893 -1;17820 -1;19602 -1;19645 -1;20991 -1;22794 -1;26833 -1;26884 -1;30820 -1;23009 -1;27050 -1;27108 -1;31092 -1;30564 -1;36859 -1;36896 -1;37976 -1;32112 -1;32310 -1;32663 -1;33284 -1;38176 -1;38215 -1;38735 -1;38790 -1;38352 -1;38873 -1;38952 -1;39120 -1;39264 -1;39433 -1;39602 -1;39798 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08893 B10560.0;17820 B10560.1;19602 B10560.2;19645 B10560.3;20991 B10560.4;22794 B10560.5;26833 B10560.6;26884 B10560.7;30820 B10560.8;23009 B10560.9;27050 B10560.10;27108 B10560.11;31092 B10560.12;30564 B10560.13;36859 B10560.14;36896 B10560.15;37976 B10560.16;32112 B10560.17;32310 B10560.18;32663 B10560.19;33284 B10560.20;38176 B10560.100;38215 B10560.22;38735 B10560.23;38790 B10560.24;38352 B10560.25;38873 B10560.111;38952 B10560.27;39120 B10560.28;39264 B10560.29;39433 B10560.30;39602 B10560.31;39798 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1414065) 67108864, degreeTerms% "08887 1;08892 -1;18197 -1;19602 -1;20092 -1;20991 -1;24846 -1;26833 -1;28235 -1;30820 -1;26596 -1;27050 -1;30936 -1;31092 -1;34896 -1;36859 -1;37918 -1;37976 -1;27675 -1;32310 -1;29805 -1;33284 -1;35032 -1;38215 -1;37184 -1;38790 -1;38830 -1;38873 -1;39029 -1;39120 -1;39342 -1;39433 -1;39693 -1;39798 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08892 B10560.0;18197 B10560.33;19602 B10560.2;20092 B10560.34;20991 B10560.4;24846 B10560.35;26833 B10560.6;28235 B10560.36;30820 B10560.8;26596 B10560.37;27050 B10560.10;30936 B10560.38;31092 B10560.12;34896 B10560.39;36859 B10560.14;37918 B10560.40;37976 B10560.16;27675 B10560.41;32310 B10560.18;29805 B10560.42;33284 B10560.20;35032 B10560.43;38215 B10560.22;37184 B10560.44;38790 B10560.24;38830 B10560.113;38873 B10560.111;39029 B10560.46;39120 B10560.28;39342 B10560.47;39433 B10560.30;39693 B10560.48;39798 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-103619) 33554432, degreeTerms% "08887 1;08891 -1;18521 -1;19645 -1;20092 -1;20991 -1;26443 -1;26884 -1;28235 -1;30820 -1;26758 -1;27108 -1;30936 -1;31092 -1;36796 -1;36896 -1;37918 -1;37976 -1;28488 -1;32663 -1;29805 -1;33284 -1;37071 -1;38735 -1;37184 -1;38790 -1;38909 -1;38952 -1;39029 -1;39120 -1;39511 -1;39602 -1;39693 -1;39798 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08891 B10560.0;18521 B10560.49;19645 B10560.3;20092 B10560.34;20991 B10560.4;26443 B10560.50;26884 B10560.7;28235 B10560.36;30820 B10560.8;26758 B10560.51;27108 B10560.11;30936 B10560.38;31092 B10560.12;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.16;28488 B10560.53;32663 B10560.19;29805 B10560.42;33284 B10560.20;37071 B10560.54;38735 B10560.23;37184 B10560.44;38790 B10560.24;38909 B10560.55;38952 B10560.27;39029 B10560.46;39120 B10560.28;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-375137) 67108864, degreeTerms% "08887 1;08890 -1;21875 -1;22794 -1;24846 -1;26833 -1;26443 -1;26884 -1;28235 -1;30820 -1;28154 -1;30564 -1;34896 -1;36859 -1;36796 -1;36896 -1;37918 -1;37976 -1;32220 -1;38176 -1;35032 -1;38215 -1;37071 -1;38735 -1;37184 -1;38790 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39602 -1;39693 -1;39798 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08890 B10560.0;21875 B10560.57;22794 B10560.5;24846 B10560.35;26833 B10560.6;26443 B10560.50;26884 B10560.7;28235 B10560.36;30820 B10560.8;28154 B10560.58;30564 B10560.13;34896 B10560.39;36859 B10560.14;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.16;32220 B10560.59;38176 B10560.100;35032 B10560.43;38215 B10560.22;37071 B10560.54;38735 B10560.23;37184 B10560.44;38790 B10560.24;39186 B10560.60;39264 B10560.29;39342 B10560.47;39433 B10560.30;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-729031) 67108864, degreeTerms% "08887 1;08889 -1;22546 -1;23009 -1;26596 -1;27050 -1;26758 -1;27108 -1;30936 -1;31092 -1;28154 -1;30564 -1;34896 -1;36859 -1;36796 -1;36896 -1;37918 -1;37976 -1;38286 -1;38352 -1;38830 -1;38873 -1;38909 -1;38952 -1;39029 -1;39120 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39602 -1;39693 -1;39798 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08889 B10560.0;22546 B10560.61;23009 B10560.9;26596 B10560.37;27050 B10560.10;26758 B10560.51;27108 B10560.11;30936 B10560.38;31092 B10560.12;28154 B10560.58;30564 B10560.13;34896 B10560.39;36859 B10560.14;36796 B10560.52;36896 B10560.15;37918 B10560.40;37976 B10560.16;38286 B10560.66;38352 B10560.25;38830 B10560.113;38873 B10560.111;38909 B10560.55;38952 B10560.27;39029 B10560.46;39120 B10560.28;39186 B10560.60;39264 B10560.29;39342 B10560.47;39433 B10560.30;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-388961) 16777216, degreeTerms% "08887 1;08888 -1;26536 -1;32112 -1;27675 -1;32310 -1;28488 -1;32663 -1;29805 -1;33284 -1;32220 -1;38176 -1;35032 -1;38215 -1;37071 -1;38735 -1;37184 -1;38790 -1;38286 -1;38352 -1;38830 -1;38873 -1;38909 -1;38952 -1;39029 -1;39120 -1;39186 -1;39264 -1;39342 -1;39433 -1;39511 -1;39602 -1;39693 -1;39798 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08888 B10560.0;26536 B10560.63;32112 B10560.17;27675 B10560.41;32310 B10560.18;28488 B10560.53;32663 B10560.19;29805 B10560.42;33284 B10560.20;32220 B10560.59;38176 B10560.100;35032 B10560.43;38215 B10560.22;37071 B10560.54;38735 B10560.23;37184 B10560.44;38790 B10560.24;38286 B10560.66;38352 B10560.25;38830 B10560.113;38873 B10560.111;38909 B10560.55;38952 B10560.27;39029 B10560.46;39120 B10560.28;39186 B10560.60;39264 B10560.29;39342 B10560.47;39433 B10560.30;39511 B10560.56;39602 B10560.31;39693 B10560.48;39798 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2001047) 67108864, degreeTerms% "03037 1;03039 -1;08900 -1;10189 -1;10492 -1;11438 -1;12708 -1;13327 -1;13678 -1;14256 -1;13564 -1;14641 -1;14791 -1;15079 -1;14846 -1;15096 -1;15246 -1;15408 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03039 B10560.67;08900 B10560.68;10189 B10560.69;10492 B10560.70;11438 B10560.71;12708 B10560.130;13327 B10560.73;13678 B10560.118;14256 B10560.75;13564 B10560.115;14641 B10560.77;14791 B10560.119;15079 B10560.79;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2563399) 67108864, degreeTerms% "03037 1;03051 -1;05805 -1;10189 -1;08031 -1;11438 -1;08036 -1;13327 -1;10886 -1;14256 -1;10193 -1;14641 -1;13332 -1;15079 -1;11442 -1;15096 -1;14269 -1;15408 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03051 B10560.67;05805 B10560.84;08031 B10560.85;08036 B10560.86;10886 B10560.87;10189 B10560.69;11438 B10560.71;13327 B10560.73;14256 B10560.75;10193 B10560.88;13332 B10560.89;11442 B10560.90;14269 B10560.91;14641 B10560.77;15079 B10560.79;15096 B10560.105;15408 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2474217) 67108864, degreeTerms% "03037 1;03046 -1;06469 -1;10492 -1;08031 -1;11438 -1;10229 -1;13678 -1;10886 -1;14256 -1;12602 -1;14791 -1;13332 -1;15079 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03046 B10560.67;06469 B10560.92;08031 B10560.85;10229 B10560.127;10886 B10560.87;10492 B10560.70;11438 B10560.71;13678 B10560.118;14256 B10560.75;12602 B10560.121;13332 B10560.89;13702 B10560.126;14269 B10560.91;14791 B10560.119;15079 B10560.79;15246 B10560.82;15408 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-549017) 33554432, degreeTerms% "03037 1;03042 -1;06503 -1;12708 -1;08036 -1;13327 -1;10229 -1;13678 -1;10886 -1;14256 -1;10517 -1;14846 -1;11442 -1;15096 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03042 B10560.67;06503 B10560.96;08036 B10560.86;10229 B10560.127;10886 B10560.87;12708 B10560.130;13327 B10560.73;13678 B10560.118;14256 B10560.75;10517 B10560.97;11442 B10560.90;13702 B10560.126;14269 B10560.91;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-488009) 33554432, degreeTerms% "03037 1;03038 -1;08749 -1;13564 -1;10193 -1;14641 -1;12602 -1;14791 -1;13332 -1;15079 -1;10517 -1;14846 -1;11442 -1;15096 -1;13702 -1;15246 -1;14269 -1;15408 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03038 B10560.67;08749 B10560.98;10193 B10560.88;12602 B10560.121;13332 B10560.89;10517 B10560.97;11442 B10560.90;13702 B10560.126;14269 B10560.91;13564 B10560.115;14641 B10560.77;14791 B10560.119;15079 B10560.79;14846 B10560.129;15096 B10560.105;15246 B10560.82;15408 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5416019) 67108864, degreeTerms% "08894 1;08900 -1;17821 -1;19603 -1;19646 -1;20993 -1;22798 -1;26834 -1;26886 -1;30822 -1;22999 -1;27049 -1;27099 -1;31090 -1;30567 -1;36861 -1;36897 -1;37977 -1;32113 -1;32311 -1;32664 -1;33285 -1;38177 -1;38216 -1;38736 -1;38791 -1;38351 -1;38874 -1;38949 -1;39121 -1;39265 -1;39434 -1;39603 -1;39799 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08900 B10560.0;17821 B10560.1;19603 B10560.2;19646 B10560.3;20993 B10560.4;22798 B10560.5;26834 B10560.6;26886 B10560.7;30822 B10560.8;22999 B10560.9;27049 B10560.10;27099 B10560.11;31090 B10560.12;30567 B10560.13;36861 B10560.14;36897 B10560.15;37977 B10560.16;32113 B10560.17;32311 B10560.18;32664 B10560.19;33285 B10560.20;38177 B10560.100;38216 B10560.22;38736 B10560.23;38791 B10560.24;38351 B10560.25;38874 B10560.26;38949 B10560.27;39121 B10560.28;39265 B10560.29;39434 B10560.30;39603 B10560.31;39799 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2674543) 67108864, degreeTerms% "08894 1;08899 -1;18198 -1;19603 -1;20093 -1;20993 -1;24849 -1;26834 -1;28237 -1;30822 -1;26593 -1;27049 -1;30934 -1;31090 -1;34898 -1;36861 -1;37919 -1;37977 -1;27676 -1;32311 -1;29806 -1;33285 -1;35035 -1;38216 -1;37185 -1;38791 -1;38831 -1;38874 -1;39030 -1;39121 -1;39343 -1;39434 -1;39694 -1;39799 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08899 B10560.0;18198 B10560.33;19603 B10560.2;20093 B10560.34;20993 B10560.4;24849 B10560.35;26834 B10560.6;28237 B10560.36;30822 B10560.8;26593 B10560.37;27049 B10560.10;30934 B10560.38;31090 B10560.12;34898 B10560.39;36861 B10560.14;37919 B10560.40;37977 B10560.16;27676 B10560.41;32311 B10560.18;29806 B10560.42;33285 B10560.20;35035 B10560.43;38216 B10560.22;37185 B10560.44;38791 B10560.24;38831 B10560.45;38874 B10560.26;39030 B10560.46;39121 B10560.28;39343 B10560.47;39434 B10560.30;39694 B10560.48;39799 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (316797) 67108864, degreeTerms% "08894 1;08898 -1;18522 -1;19646 -1;20093 -1;20993 -1;26445 -1;26886 -1;28237 -1;30822 -1;26747 -1;27099 -1;30934 -1;31090 -1;36797 -1;36897 -1;37919 -1;37977 -1;28490 -1;32664 -1;29806 -1;33285 -1;37072 -1;38736 -1;37185 -1;38791 -1;38906 -1;38949 -1;39030 -1;39121 -1;39512 -1;39603 -1;39694 -1;39799 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08898 B10560.0;18522 B10560.49;19646 B10560.3;20093 B10560.34;20993 B10560.4;26445 B10560.50;26886 B10560.7;28237 B10560.36;30822 B10560.8;26747 B10560.51;27099 B10560.11;30934 B10560.38;31090 B10560.12;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.16;28490 B10560.53;32664 B10560.19;29806 B10560.42;33285 B10560.20;37072 B10560.54;38736 B10560.23;37185 B10560.44;38791 B10560.24;38906 B10560.55;38949 B10560.27;39030 B10560.46;39121 B10560.28;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1992753) 67108864, degreeTerms% "08894 1;08897 -1;21881 -1;22798 -1;24849 -1;26834 -1;26445 -1;26886 -1;28237 -1;30822 -1;28157 -1;30567 -1;34898 -1;36861 -1;36797 -1;36897 -1;37919 -1;37977 -1;32228 -1;38177 -1;35035 -1;38216 -1;37072 -1;38736 -1;37185 -1;38791 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39603 -1;39694 -1;39799 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08897 B10560.0;21881 B10560.57;22798 B10560.5;24849 B10560.35;26834 B10560.6;26445 B10560.50;26886 B10560.7;28237 B10560.36;30822 B10560.8;28157 B10560.58;30567 B10560.13;34898 B10560.39;36861 B10560.14;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.16;32228 B10560.59;38177 B10560.100;35035 B10560.43;38216 B10560.22;37072 B10560.54;38736 B10560.23;37185 B10560.44;38791 B10560.24;39187 B10560.60;39265 B10560.29;39343 B10560.47;39434 B10560.30;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1856753) 67108864, degreeTerms% "08894 1;08896 -1;22537 -1;22999 -1;26593 -1;27049 -1;26747 -1;27099 -1;30934 -1;31090 -1;28157 -1;30567 -1;34898 -1;36861 -1;36797 -1;36897 -1;37919 -1;37977 -1;38273 -1;38351 -1;38831 -1;38874 -1;38906 -1;38949 -1;39030 -1;39121 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39603 -1;39694 -1;39799 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08896 B10560.0;22537 B10560.65;22999 B10560.9;26593 B10560.37;27049 B10560.10;26747 B10560.51;27099 B10560.11;30934 B10560.38;31090 B10560.12;28157 B10560.58;30567 B10560.13;34898 B10560.39;36861 B10560.14;36797 B10560.52;36897 B10560.15;37919 B10560.40;37977 B10560.16;38273 B10560.66;38351 B10560.25;38831 B10560.45;38874 B10560.26;38906 B10560.55;38949 B10560.27;39030 B10560.46;39121 B10560.28;39187 B10560.60;39265 B10560.29;39343 B10560.47;39434 B10560.30;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1108907) 33554432, degreeTerms% "08894 1;08895 -1;26537 -1;32113 -1;27676 -1;32311 -1;28490 -1;32664 -1;29806 -1;33285 -1;32228 -1;38177 -1;35035 -1;38216 -1;37072 -1;38736 -1;37185 -1;38791 -1;38273 -1;38351 -1;38831 -1;38874 -1;38906 -1;38949 -1;39030 -1;39121 -1;39187 -1;39265 -1;39343 -1;39434 -1;39512 -1;39603 -1;39694 -1;39799 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08895 B10560.0;26537 B10560.63;32113 B10560.17;27676 B10560.41;32311 B10560.18;28490 B10560.53;32664 B10560.19;29806 B10560.42;33285 B10560.20;32228 B10560.59;38177 B10560.100;35035 B10560.43;38216 B10560.22;37072 B10560.54;38736 B10560.23;37185 B10560.44;38791 B10560.24;38273 B10560.66;38351 B10560.25;38831 B10560.45;38874 B10560.26;38906 B10560.55;38949 B10560.27;39030 B10560.46;39121 B10560.28;39187 B10560.60;39265 B10560.29;39343 B10560.47;39434 B10560.30;39512 B10560.56;39603 B10560.31;39694 B10560.48;39799 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-251405) 67108864, degreeTerms% "03058 1;03060 -1;08907 -1;10208 -1;10583 -1;11458 -1;12738 -1;13346 -1;13772 -1;14284 -1;13524 -1;14637 -1;14784 -1;15105 -1;14871 -1;15122 -1;15252 -1;15414 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03060 B10560.67;08907 B10560.68;10208 B10560.69;10583 B10560.70;11458 B10560.71;12738 B10560.72;13346 B10560.73;13772 B10560.118;14284 B10560.75;13524 B10560.115;14637 B10560.116;14784 B10560.119;15105 B10560.79;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1396261) 33554432, degreeTerms% "03058 1;03072 -1;05812 -1;10208 -1;08044 -1;11458 -1;08062 -1;13346 -1;10919 -1;14284 -1;10180 -1;14637 -1;13364 -1;15105 -1;11469 -1;15122 -1;14315 -1;15414 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03072 B10560.67;05812 B10560.84;08044 B10560.85;08062 B10560.86;10919 B10560.87;10208 B10560.69;11458 B10560.71;13346 B10560.73;14284 B10560.75;10180 B10560.117;13364 B10560.89;11469 B10560.90;14315 B10560.91;14637 B10560.116;15105 B10560.79;15122 B10560.105;15414 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-34367) 2097152, degreeTerms% "03058 1;03067 -1;06511 -1;10583 -1;08044 -1;11458 -1;10250 -1;13772 -1;10919 -1;14284 -1;12588 -1;14784 -1;13364 -1;15105 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03067 B10560.67;06511 B10560.92;08044 B10560.85;10250 B10560.127;10919 B10560.87;10583 B10560.70;11458 B10560.71;13772 B10560.118;14284 B10560.75;12588 B10560.121;13364 B10560.89;13803 B10560.126;14315 B10560.91;14784 B10560.119;15105 B10560.79;15252 B10560.82;15414 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1531569) 33554432, degreeTerms% "03058 1;03063 -1;06650 -1;12738 -1;08062 -1;13346 -1;10250 -1;13772 -1;10919 -1;14284 -1;10706 -1;14871 -1;11469 -1;15122 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03063 B10560.67;06650 B10560.96;08062 B10560.86;10250 B10560.127;10919 B10560.87;12738 B10560.72;13346 B10560.73;13772 B10560.118;14284 B10560.75;10706 B10560.97;11469 B10560.90;13803 B10560.126;14315 B10560.91;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-74195) 8388608, degreeTerms% "03058 1;03059 -1;08714 -1;13524 -1;10180 -1;14637 -1;12588 -1;14784 -1;13364 -1;15105 -1;10706 -1;14871 -1;11469 -1;15122 -1;13803 -1;15252 -1;14315 -1;15414 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03059 B10560.67;08714 B10560.98;10180 B10560.117;12588 B10560.121;13364 B10560.89;10706 B10560.97;11469 B10560.90;13803 B10560.126;14315 B10560.91;13524 B10560.115;14637 B10560.116;14784 B10560.119;15105 B10560.79;14871 B10560.129;15122 B10560.105;15252 B10560.82;15414 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-445397) 33554432, degreeTerms% "08901 1;08907 -1;17822 -1;19604 -1;19650 -1;20994 -1;22808 -1;26836 -1;26895 -1;30824 -1;22995 -1;27048 -1;27097 -1;31089 -1;30579 -1;36862 -1;36900 -1;37978 -1;32117 -1;32316 -1;32672 -1;33290 -1;38180 -1;38220 -1;38743 -1;38794 -1;38350 -1;38873 -1;38948 -1;39122 -1;39266 -1;39435 -1;39604 -1;39800 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08907 B10560.0;17822 B10560.1;19604 B10560.2;19650 B10560.3;20994 B10560.4;22808 B10560.5;26836 B10560.6;26895 B10560.7;30824 B10560.8;22995 B10560.9;27048 B10560.10;27097 B10560.11;31089 B10560.12;30579 B10560.13;36862 B10560.14;36900 B10560.15;37978 B10560.16;32117 B10560.17;32316 B10560.18;32672 B10560.19;33290 B10560.20;38180 B10560.100;38220 B10560.22;38743 B10560.23;38794 B10560.24;38350 B10560.25;38873 B10560.26;38948 B10560.27;39122 B10560.28;39266 B10560.29;39435 B10560.30;39604 B10560.31;39800 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7399) 524288, degreeTerms% "08901 1;08906 -1;18199 -1;19604 -1;20096 -1;20994 -1;24855 -1;26836 -1;28246 -1;30824 -1;26591 -1;27048 -1;30932 -1;31089 -1;34901 -1;36862 -1;37922 -1;37978 -1;27680 -1;32316 -1;29810 -1;33290 -1;35044 -1;38220 -1;37190 -1;38794 -1;38830 -1;38873 -1;39031 -1;39122 -1;39344 -1;39435 -1;39695 -1;39800 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08906 B10560.0;18199 B10560.33;19604 B10560.2;20096 B10560.34;20994 B10560.4;24855 B10560.35;26836 B10560.6;28246 B10560.36;30824 B10560.8;26591 B10560.37;27048 B10560.10;30932 B10560.38;31089 B10560.12;34901 B10560.39;36862 B10560.14;37922 B10560.40;37978 B10560.16;27680 B10560.41;32316 B10560.18;29810 B10560.42;33290 B10560.20;35044 B10560.43;38220 B10560.22;37190 B10560.44;38794 B10560.24;38830 B10560.45;38873 B10560.26;39031 B10560.46;39122 B10560.28;39344 B10560.47;39435 B10560.30;39695 B10560.48;39800 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-55525) 4194304, degreeTerms% "08901 1;08905 -1;18529 -1;19650 -1;20096 -1;20994 -1;26450 -1;26895 -1;28246 -1;30824 -1;26745 -1;27097 -1;30932 -1;31089 -1;36804 -1;36900 -1;37922 -1;37978 -1;28505 -1;32672 -1;29810 -1;33290 -1;37079 -1;38743 -1;37190 -1;38794 -1;38905 -1;38948 -1;39031 -1;39122 -1;39513 -1;39604 -1;39695 -1;39800 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08905 B10560.0;18529 B10560.49;19650 B10560.3;20096 B10560.34;20994 B10560.4;26450 B10560.50;26895 B10560.7;28246 B10560.36;30824 B10560.8;26745 B10560.51;27097 B10560.11;30932 B10560.38;31089 B10560.12;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.16;28505 B10560.53;32672 B10560.19;29810 B10560.42;33290 B10560.20;37079 B10560.54;38743 B10560.23;37190 B10560.44;38794 B10560.24;38905 B10560.55;38948 B10560.27;39031 B10560.46;39122 B10560.28;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1248869) 33554432, degreeTerms% "08901 1;08904 -1;21902 -1;22808 -1;24855 -1;26836 -1;26450 -1;26895 -1;28246 -1;30824 -1;28175 -1;30579 -1;34901 -1;36862 -1;36804 -1;36900 -1;37922 -1;37978 -1;32264 -1;38180 -1;35044 -1;38220 -1;37079 -1;38743 -1;37190 -1;38794 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;39604 -1;39695 -1;39800 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08904 B10560.0;21902 B10560.57;22808 B10560.5;24855 B10560.35;26836 B10560.6;26450 B10560.50;26895 B10560.7;28246 B10560.36;30824 B10560.8;28175 B10560.58;30579 B10560.13;34901 B10560.39;36862 B10560.14;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.16;32264 B10560.59;38180 B10560.100;35044 B10560.43;38220 B10560.22;37079 B10560.54;38743 B10560.23;37190 B10560.44;38794 B10560.24;39188 B10560.60;39266 B10560.29;39344 B10560.47;39435 B10560.30;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217123) 16777216, degreeTerms% "08901 1;08903 -1;22531 -1;22995 -1;26591 -1;27048 -1;26745 -1;27097 -1;30932 -1;31089 -1;28175 -1;30579 -1;34901 -1;36862 -1;36804 -1;36900 -1;37922 -1;37978 -1;38266 -1;38350 -1;38830 -1;38873 -1;38905 -1;38948 -1;39031 -1;39122 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;39604 -1;39695 -1;39800 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08903 B10560.0;22531 B10560.65;22995 B10560.9;26591 B10560.37;27048 B10560.10;26745 B10560.51;27097 B10560.11;30932 B10560.38;31089 B10560.12;28175 B10560.58;30579 B10560.13;34901 B10560.39;36862 B10560.14;36804 B10560.52;36900 B10560.15;37922 B10560.40;37978 B10560.16;38266 B10560.66;38350 B10560.25;38830 B10560.45;38873 B10560.26;38905 B10560.55;38948 B10560.27;39031 B10560.46;39122 B10560.28;39188 B10560.60;39266 B10560.29;39344 B10560.47;39435 B10560.30;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-713155) 33554432, degreeTerms% "08901 1;08902 -1;26539 -1;32117 -1;27680 -1;32316 -1;28505 -1;32672 -1;29810 -1;33290 -1;32264 -1;38180 -1;35044 -1;38220 -1;37079 -1;38743 -1;37190 -1;38794 -1;38266 -1;38350 -1;38830 -1;38873 -1;38905 -1;38948 -1;39031 -1;39122 -1;39188 -1;39266 -1;39344 -1;39435 -1;39513 -1;39604 -1;39695 -1;39800 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08902 B10560.0;26539 B10560.63;32117 B10560.17;27680 B10560.41;32316 B10560.18;28505 B10560.53;32672 B10560.19;29810 B10560.42;33290 B10560.20;32264 B10560.59;38180 B10560.100;35044 B10560.43;38220 B10560.22;37079 B10560.54;38743 B10560.23;37190 B10560.44;38794 B10560.24;38266 B10560.66;38350 B10560.25;38830 B10560.45;38873 B10560.26;38905 B10560.55;38948 B10560.27;39031 B10560.46;39122 B10560.28;39188 B10560.60;39266 B10560.29;39344 B10560.47;39435 B10560.30;39513 B10560.56;39604 B10560.31;39695 B10560.48;39800 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-58141) 8388608, degreeTerms% "03341 1;03344 -1;08914 -1;10731 -1;10875 -1;11639 -1;13419 -1;14106 -1;14245 -1;14422 -1;13832 -1;14885 -1;15048 -1;15292 -1;15457 -1;15568 -1;15635 -1;15741 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03344 B10560.131;08914 B10560.132;10731 B10560.133;10875 B10560.134;11639 B10560.135;13419 B10560.136;14106 B10560.137;14245 B10560.138;14422 B10560.139;13832 B10560.140;14885 B10560.141;15048 B10560.142;15292 B10560.143;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B10560.147"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-615131) 67108864, degreeTerms% "03341 1;03353 -1;06859 -1;10731 -1;08160 -1;11639 -1;10796 -1;14106 -1;11683 -1;14422 -1;13236 -1;14885 -1;14555 -1;15292 -1;15017 -1;15568 -1;15361 -1;15741 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03353 B10560.131;06859 B10560.148;08160 B10560.149;10731 B10560.133;11639 B10560.135;10796 B10560.150;11683 B10560.151;14106 B10560.137;14422 B10560.139;13236 B10560.152;14555 B10560.153;14885 B10560.141;15292 B10560.143;15017 B10560.154;15361 B10560.155;15568 B10560.145;15741 B10560.147"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-56081) 8388608, degreeTerms% "03341 1;03348 -1;06970 -1;10875 -1;08160 -1;11639 -1;10894 -1;14245 -1;11683 -1;14422 -1;13366 -1;15048 -1;14555 -1;15292 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03348 B10560.131;06970 B10560.156;08160 B10560.149;10875 B10560.134;11639 B10560.135;10894 B10560.157;11683 B10560.151;14245 B10560.138;14422 B10560.139;13366 B10560.158;14555 B10560.153;15048 B10560.142;15292 B10560.143;15103 B10560.159;15361 B10560.155;15635 B10560.146;15741 B10560.147"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-123787) 16777216, degreeTerms% "03341 1;03343 -1;09051 -1;13419 -1;10796 -1;14106 -1;10894 -1;14245 -1;11683 -1;14422 -1;14040 -1;15457 -1;15017 -1;15568 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03343 B10560.131;09051 B10560.160;10796 B10560.150;10894 B10560.157;11683 B10560.151;13419 B10560.136;14106 B10560.137;14245 B10560.138;14422 B10560.139;14040 B10560.161;15017 B10560.154;15103 B10560.159;15361 B10560.155;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B10560.147"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-551805) 67108864, degreeTerms% "03341 1;03342 -1;12104 -1;13832 -1;13236 -1;14885 -1;13366 -1;15048 -1;14555 -1;15292 -1;14040 -1;15457 -1;15017 -1;15568 -1;15103 -1;15635 -1;15361 -1;15741 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03342 B10560.131;12104 B10560.162;13236 B10560.152;13366 B10560.158;14555 B10560.153;13832 B10560.140;14885 B10560.141;15048 B10560.142;15292 B10560.143;14040 B10560.161;15017 B10560.154;15103 B10560.159;15361 B10560.155;15457 B10560.144;15568 B10560.145;15635 B10560.146;15741 B10560.147"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7377) 2097152, degreeTerms% "08908 1;08914 -1;17823 -1;19660 -1;19671 -1;20995 -1;22851 -1;26905 -1;26917 -1;30827 -1;23076 -1;27118 -1;27130 -1;31095 -1;30668 -1;36909 -1;36918 -1;37979 -1;32559 -1;32786 -1;32824 -1;33886 -1;38191 -1;38760 -1;38766 -1;39808 -1;38404 -1;39045 -1;39057 -1;39861 -1;39977 -1;40155 -1;40164 -1;40314 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08914 B10560.163;17823 B10560.164;19660 B10560.165;19671 B10560.166;20995 B10560.167;22851 B10560.168;26905 B10560.169;26917 B10560.170;30827 B10560.171;23076 B10560.172;27118 B10560.173;27130 B10560.174;31095 B10560.175;30668 B10560.176;36909 B10560.177;36918 B10560.178;37979 B10560.179;32559 B10560.180;32786 B10560.181;32824 B10560.182;33886 B10560.183;38191 B10560.184;38760 B10560.185;38766 B10560.186;39808 B10560.187;38404 B10560.188;39045 B10560.189;39057 B10560.190;39861 B10560.191;39977 B10560.192;40155 B10560.193;40164 B10560.194;40314 B10560.195"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-11931) 16777216, degreeTerms% "08908 1;08913 -1;18557 -1;19660 -1;20391 -1;20995 -1;26459 -1;26905 -1;28965 -1;30827 -1;26773 -1;27118 -1;30939 -1;31095 -1;36817 -1;36909 -1;37924 -1;37979 -1;28720 -1;32786 -1;29950 -1;33886 -1;37139 -1;38760 -1;37517 -1;39808 -1;38954 -1;39045 -1;39824 -1;39861 -1;40050 -1;40155 -1;40238 -1;40314 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08913 B10560.163;18557 B10560.196;19660 B10560.165;20391 B10560.197;20995 B10560.167;26459 B10560.198;26905 B10560.169;28965 B10560.199;30827 B10560.171;26773 B10560.200;27118 B10560.173;30939 B10560.201;31095 B10560.175;36817 B10560.202;36909 B10560.177;37924 B10560.203;37979 B10560.179;28720 B10560.204;32786 B10560.181;29950 B10560.205;33886 B10560.183;37139 B10560.206;38760 B10560.185;37517 B10560.207;39808 B10560.187;38954 B10560.208;39045 B10560.189;39824 B10560.209;39861 B10560.191;40050 B10560.210;40155 B10560.193;40238 B10560.211;40314 B10560.195"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (8453) 67108864, degreeTerms% "08908 1;08912 -1;18597 -1;19671 -1;20391 -1;20995 -1;26466 -1;26917 -1;28965 -1;30827 -1;26784 -1;27130 -1;30939 -1;31095 -1;36825 -1;36918 -1;37924 -1;37979 -1;28754 -1;32824 -1;29950 -1;33886 -1;37177 -1;38766 -1;37517 -1;39808 -1;38966 -1;39057 -1;39824 -1;39861 -1;40059 -1;40164 -1;40238 -1;40314 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08912 B10560.163;18597 B10560.212;19671 B10560.166;20391 B10560.197;20995 B10560.167;26466 B10560.213;26917 B10560.170;28965 B10560.199;30827 B10560.171;26784 B10560.214;27130 B10560.174;30939 B10560.201;31095 B10560.175;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B10560.179;28754 B10560.216;32824 B10560.182;29950 B10560.205;33886 B10560.183;37177 B10560.217;38766 B10560.186;37517 B10560.207;39808 B10560.187;38966 B10560.218;39057 B10560.190;39824 B10560.209;39861 B10560.191;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-230751) 33554432, degreeTerms% "08908 1;08911 -1;22505 -1;22851 -1;26459 -1;26905 -1;26466 -1;26917 -1;28965 -1;30827 -1;30332 -1;30668 -1;36817 -1;36909 -1;36825 -1;36918 -1;37924 -1;37979 -1;37015 -1;38191 -1;37139 -1;38760 -1;37177 -1;38766 -1;37517 -1;39808 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;40164 -1;40238 -1;40314 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08911 B10560.163;22505 B10560.220;22851 B10560.168;26459 B10560.198;26905 B10560.169;26466 B10560.213;26917 B10560.170;28965 B10560.199;30827 B10560.171;30332 B10560.221;30668 B10560.176;36817 B10560.202;36909 B10560.177;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B10560.179;37015 B10560.222;38191 B10560.184;37139 B10560.206;38760 B10560.185;37177 B10560.217;38766 B10560.186;37517 B10560.207;39808 B10560.187;39916 B10560.223;39977 B10560.192;40050 B10560.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-221541) 67108864, degreeTerms% "08908 1;08910 -1;22578 -1;23076 -1;26773 -1;27118 -1;26784 -1;27130 -1;30939 -1;31095 -1;30332 -1;30668 -1;36817 -1;36909 -1;36825 -1;36918 -1;37924 -1;37979 -1;38353 -1;38404 -1;38954 -1;39045 -1;38966 -1;39057 -1;39824 -1;39861 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;40164 -1;40238 -1;40314 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08910 B10560.163;22578 B10560.224;23076 B10560.172;26773 B10560.200;27118 B10560.173;26784 B10560.214;27130 B10560.174;30939 B10560.201;31095 B10560.175;30332 B10560.221;30668 B10560.176;36817 B10560.202;36909 B10560.177;36825 B10560.215;36918 B10560.178;37924 B10560.203;37979 B10560.179;38353 B10560.225;38404 B10560.188;38954 B10560.208;39045 B10560.189;38966 B10560.218;39057 B10560.190;39824 B10560.209;39861 B10560.191;39916 B10560.223;39977 B10560.192;40050 B10560.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1505683) 67108864, degreeTerms% "08908 1;08909 -1;28108 -1;32559 -1;28720 -1;32786 -1;28754 -1;32824 -1;29950 -1;33886 -1;37015 -1;38191 -1;37139 -1;38760 -1;37177 -1;38766 -1;37517 -1;39808 -1;38353 -1;38404 -1;38954 -1;39045 -1;38966 -1;39057 -1;39824 -1;39861 -1;39916 -1;39977 -1;40050 -1;40155 -1;40059 -1;40164 -1;40238 -1;40314 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08909 B10560.163;28108 B10560.226;32559 B10560.180;28720 B10560.204;32786 B10560.181;28754 B10560.216;32824 B10560.182;29950 B10560.205;33886 B10560.183;37015 B10560.222;38191 B10560.184;37139 B10560.206;38760 B10560.185;37177 B10560.217;38766 B10560.186;37517 B10560.207;39808 B10560.187;38353 B10560.225;38404 B10560.188;38954 B10560.208;39045 B10560.189;38966 B10560.218;39057 B10560.190;39824 B10560.209;39861 B10560.191;39916 B10560.223;39977 B10560.192;40050 B10560.210;40155 B10560.193;40059 B10560.219;40164 B10560.194;40238 B10560.211;40314 B10560.195"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-477535) 33554432, degreeTerms% "03399 1;03402 -1;08920 -1;10764 -2;11658 -1;13425 -1;14133 -2;14440 -1;13838 -1;14918 -2;15318 -1;15463 -1;15585 -2;15758 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03402 B10560.131;08920 B10560.132;10764 B10560.133;10764 B10560.227;11658 B10560.135;13425 B10560.228;14133 B10560.137;14133 B10560.138;14440 B10560.139;13838 B10560.140;14918 B10560.141;14918 B10560.229;15318 B10560.143;15463 B10560.230;15585 B10560.145;15585 B10560.146;15758 B10560.147"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-535371) 67108864, degreeTerms% "03399 1;03406 -1;06886 -1;10764 -1;08178 -1;11658 -1;10814 -1;14133 -1;11703 -1;14440 -1;13270 -1;14918 -1;14571 -1;15318 -1;15034 -1;15585 -1;15373 -1;15758 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03406 B10560.231;06886 B10560.148;08178 B10560.149;10764 B10560.133;11658 B10560.135;10814 B10560.150;11703 B10560.151;14133 B10560.137;14440 B10560.139;13270 B10560.152;14571 B10560.153;14918 B10560.141;15318 B10560.143;15034 B10560.154;15373 B10560.155;15585 B10560.145;15758 B10560.147"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-535371) 67108864, degreeTerms% "03399 1;03406 -1;06886 -1;10764 -1;08178 -1;11658 -1;10814 -1;14133 -1;11703 -1;14440 -1;13270 -1;14918 -1;14571 -1;15318 -1;15034 -1;15585 -1;15373 -1;15758 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-150301) 33554432, degreeTerms% "03399 1;03401 -1;09065 -1;13425 -1;10814 -2;14133 -2;11703 -1;14440 -1;14047 -1;15463 -1;15034 -2;15585 -2;15373 -1;15758 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03401 B10560.131;09065 B10560.160;10814 B10560.150;10814 B10560.157;11703 B10560.151;13425 B10560.228;14133 B10560.137;14133 B10560.138;14440 B10560.139;14047 B10560.161;15034 B10560.154;15034 B10560.159;15373 B10560.155;15463 B10560.230;15585 B10560.145;15585 B10560.146;15758 B10560.147"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10736
end
