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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-317049) 67108864, degreeTerms% "03585 1;03594 -1;09213 -1;13692 -1;11297 -1;14938 -1;13717 -1;15225 -1;14950 -1;15601 -1;11508 -1;15160 -1;11855 -1;15549 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03594 B11136.107;09213 B11136.108;11297 B11136.109;11508 B11136.110;11855 B11136.111;13692 B11136.112;14938 B11136.113;15160 B11136.114;15549 B11136.115;13717 B11136.116;14950 B11136.117;15170 B11136.118;15554 B11136.119;15225 B11136.203;15601 B11136.121;15817 B11136.222;15870 B11136.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092303) 33554432, degreeTerms% "09251 1;09257 -1;17878 -1;19774 -1;19819 -1;21052 -1;23019 -1;27136 -1;27207 -1;31202 -1;23034 -1;27144 -1;27215 -1;31210 -1;30593 -1;36923 -1;36972 -1;38081 -1;34817 -1;35321 -1;35374 -1;36065 -1;38562 -1;39378 -1;39549 -1;40131 -1;38570 -1;39387 -1;39558 -1;40141 -1;40436 -1;40608 -1;40681 -1;40818 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09257 B11136.139;17878 B11136.140;19774 B11136.141;19819 B11136.142;21052 B11136.143;23019 B11136.144;27136 B11136.145;27207 B11136.218;31202 B11136.147;23034 B11136.148;27144 B11136.149;27215 B11136.219;31210 B11136.151;30593 B11136.152;36923 B11136.153;36972 B11136.208;38081 B11136.155;34817 B11136.156;35321 B11136.157;35374 B11136.158;36065 B11136.159;38562 B11136.160;39378 B11136.161;39549 B11136.162;40131 B11136.163;38570 B11136.164;39387 B11136.165;39558 B11136.166;40141 B11136.167;40436 B11136.168;40608 B11136.169;40681 B11136.170;40818 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-35887) 33554432, degreeTerms% "09251 1;09256 -1;18903 -1;19774 -1;20966 -1;21052 -1;26668 -1;27136 -1;31035 -1;31202 -1;26675 -1;27144 -1;31043 -1;31210 -1;35646 -1;36923 -1;38039 -1;38081 -1;34986 -1;35321 -1;35931 -1;36065 -1;39287 -1;39378 -1;40026 -1;40131 -1;39296 -1;39387 -1;40036 -1;40141 -1;40567 -1;40608 -1;40742 -1;40818 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09256 B11136.139;18903 B11136.226;19774 B11136.141;20966 B11136.173;21052 B11136.143;26668 B11136.174;27136 B11136.145;31035 B11136.175;31202 B11136.147;26675 B11136.176;27144 B11136.149;31043 B11136.177;31210 B11136.151;35646 B11136.227;36923 B11136.153;38039 B11136.179;38081 B11136.155;34986 B11136.228;35321 B11136.157;35931 B11136.181;36065 B11136.159;39287 B11136.182;39378 B11136.161;40026 B11136.183;40131 B11136.163;39296 B11136.184;39387 B11136.165;40036 B11136.185;40141 B11136.167;40567 B11136.186;40608 B11136.169;40742 B11136.187;40818 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1153279) 67108864, degreeTerms% "09251 1;09255 -1;19349 -1;19819 -1;20966 -1;21052 -1;26849 -1;27207 -1;31035 -1;31202 -1;26866 -1;27215 -1;31043 -1;31210 -1;36873 -1;36972 -1;38039 -1;38081 -1;35213 -1;35374 -1;35931 -1;36065 -1;39458 -1;39549 -1;40026 -1;40131 -1;39467 -1;39558 -1;40036 -1;40141 -1;40644 -1;40681 -1;40742 -1;40818 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09255 B11136.139;19349 B11136.188;19819 B11136.142;20966 B11136.173;21052 B11136.143;26849 B11136.189;27207 B11136.218;31035 B11136.175;31202 B11136.147;26866 B11136.190;27215 B11136.219;31043 B11136.177;31210 B11136.151;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B11136.155;35213 B11136.192;35374 B11136.158;35931 B11136.181;36065 B11136.159;39458 B11136.193;39549 B11136.162;40026 B11136.183;40131 B11136.163;39467 B11136.194;39558 B11136.166;40036 B11136.185;40141 B11136.167;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-49125) 2097152, degreeTerms% "09251 1;09254 -1;22551 -1;23019 -1;26668 -1;27136 -1;26849 -1;27207 -1;31035 -1;31202 -1;28924 -1;30593 -1;35646 -1;36923 -1;36873 -1;36972 -1;38039 -1;38081 -1;38509 -1;38562 -1;39287 -1;39378 -1;39458 -1;39549 -1;40026 -1;40131 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;40681 -1;40742 -1;40818 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09254 B11136.139;22551 B11136.225;23019 B11136.144;26668 B11136.174;27136 B11136.145;26849 B11136.189;27207 B11136.218;31035 B11136.175;31202 B11136.147;28924 B11136.198;30593 B11136.152;35646 B11136.227;36923 B11136.153;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B11136.155;38509 B11136.211;38562 B11136.160;39287 B11136.182;39378 B11136.161;39458 B11136.193;39549 B11136.162;40026 B11136.183;40131 B11136.163;40381 B11136.200;40436 B11136.168;40567 B11136.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-979887) 67108864, degreeTerms% "09251 1;09253 -1;22557 -1;23034 -1;26675 -1;27144 -1;26866 -1;27215 -1;31043 -1;31210 -1;28924 -1;30593 -1;35646 -1;36923 -1;36873 -1;36972 -1;38039 -1;38081 -1;38503 -1;38570 -1;39296 -1;39387 -1;39467 -1;39558 -1;40036 -1;40141 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;40681 -1;40742 -1;40818 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09253 B11136.139;22557 B11136.229;23034 B11136.148;26675 B11136.176;27144 B11136.149;26866 B11136.190;27215 B11136.219;31043 B11136.177;31210 B11136.151;28924 B11136.198;30593 B11136.152;35646 B11136.227;36923 B11136.153;36873 B11136.191;36972 B11136.208;38039 B11136.179;38081 B11136.155;38503 B11136.230;38570 B11136.164;39296 B11136.184;39387 B11136.165;39467 B11136.194;39558 B11136.166;40036 B11136.185;40141 B11136.167;40381 B11136.200;40436 B11136.168;40567 B11136.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09251 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-925865) 67108864, degreeTerms% "09251 1;09252 -1;34733 -1;34817 -1;34986 -1;35321 -1;35213 -1;35374 -1;35931 -1;36065 -1;38509 -1;38562 -1;39287 -1;39378 -1;39458 -1;39549 -1;40026 -1;40131 -1;38503 -1;38570 -1;39296 -1;39387 -1;39467 -1;39558 -1;40036 -1;40141 -1;40381 -1;40436 -1;40567 -1;40608 -1;40644 -1;40681 -1;40742 -1;40818 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09252 B11136.139;34733 B11136.201;34817 B11136.156;34986 B11136.228;35321 B11136.157;35213 B11136.192;35374 B11136.158;35931 B11136.181;36065 B11136.159;38509 B11136.211;38562 B11136.160;39287 B11136.182;39378 B11136.161;39458 B11136.193;39549 B11136.162;40026 B11136.183;40131 B11136.163;38503 B11136.230;38570 B11136.164;39296 B11136.184;39387 B11136.165;39467 B11136.194;39558 B11136.166;40036 B11136.185;40141 B11136.167;40381 B11136.200;40436 B11136.168;40567 B11136.186;40608 B11136.169;40644 B11136.195;40681 B11136.170;40742 B11136.187;40818 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-654543) 33554432, degreeTerms% "03617 1;03618 -1;09264 -1;11446 -1;11550 -1;11897 -1;13640 -1;15054 -1;15157 -1;15656 -1;13768 -1;15100 -1;15214 -1;15686 -1;15142 -1;15648 -1;15804 -1;15880 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03618 B11136.107;09264 B11136.207;11446 B11136.128;13640 B11136.116;15054 B11136.117;13768 B11136.221;15100 B11136.220;15142 B11136.217;15648 B11136.119;11550 B11136.138;11897 B11136.130;15157 B11136.203;15656 B11136.121;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B11136.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-579421) 67108864, degreeTerms% "03617 1;03628 -1;08530 -1;11446 -1;11445 -1;11897 -1;11430 -1;15054 -1;15052 -1;15656 -1;11477 -1;15100 -1;15098 -1;15686 -1;11890 -1;15648 -1;15646 -1;15880 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03628 B11136.107;08530 B11136.124;11430 B11136.109;11477 B11136.125;11890 B11136.111;11445 B11136.126;15052 B11136.113;15098 B11136.210;15646 B11136.115;11446 B11136.128;15054 B11136.117;15100 B11136.220;15648 B11136.119;11897 B11136.130;15656 B11136.121;15686 B11136.131;15880 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-87607) 16777216, degreeTerms% "03617 1;03619 -1;09262 -1;11550 -1;11445 -1;11897 -1;13637 -1;15157 -1;15052 -1;15656 -1;13765 -1;15214 -1;15098 -1;15686 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03619 B11136.107;09262 B11136.137;11445 B11136.126;13637 B11136.112;15052 B11136.113;13765 B11136.205;15098 B11136.210;15140 B11136.216;15646 B11136.115;11550 B11136.138;11897 B11136.130;15157 B11136.203;15656 B11136.121;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B11136.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-226137) 33554432, degreeTerms% "03617 1;03624 -1;09226 -1;13640 -1;11430 -1;15054 -1;13637 -1;15157 -1;15052 -1;15656 -1;11534 -1;15142 -1;11890 -1;15648 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03624 B11136.107;09226 B11136.108;11430 B11136.109;11534 B11136.110;11890 B11136.111;13637 B11136.112;15052 B11136.113;15140 B11136.216;15646 B11136.115;13640 B11136.116;15054 B11136.117;15142 B11136.217;15648 B11136.119;15157 B11136.203;15656 B11136.121;15804 B11136.204;15880 B11136.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03617 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-220447) 67108864, degreeTerms% "03617 1;03621 -1;09354 -1;13768 -1;11477 -1;15100 -1;13765 -1;15214 -1;15098 -1;15686 -1;11534 -1;15142 -1;11890 -1;15648 -1;15140 -1;15804 -1;15646 -1;15880 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03621 B11136.107;09354 B11136.132;11477 B11136.125;11534 B11136.110;11890 B11136.111;13765 B11136.205;15098 B11136.210;15140 B11136.216;15646 B11136.115;13768 B11136.221;15100 B11136.220;15142 B11136.217;15648 B11136.119;15214 B11136.206;15686 B11136.131;15804 B11136.204;15880 B11136.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-943101) 67108864, degreeTerms% "09258 1;09264 -1;17879 -1;19776 -1;19815 -1;21053 -1;23016 -1;27138 -1;27201 -1;31203 -1;23039 -1;27150 -1;27213 -1;31213 -1;30591 -1;36927 -1;36968 -1;38082 -1;34818 -1;35322 -1;35371 -1;36067 -1;38563 -1;39379 -1;39546 -1;40132 -1;38573 -1;39390 -1;39557 -1;40144 -1;40437 -1;40609 -1;40678 -1;40819 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09264 B11136.139;17879 B11136.140;19776 B11136.141;19815 B11136.142;21053 B11136.143;23016 B11136.144;27138 B11136.145;27201 B11136.218;31203 B11136.147;23039 B11136.148;27150 B11136.149;27213 B11136.219;31213 B11136.151;30591 B11136.152;36927 B11136.153;36968 B11136.208;38082 B11136.155;34818 B11136.156;35322 B11136.157;35371 B11136.158;36067 B11136.159;38563 B11136.160;39379 B11136.161;39546 B11136.162;40132 B11136.163;38573 B11136.164;39390 B11136.165;39557 B11136.166;40144 B11136.167;40437 B11136.168;40609 B11136.169;40678 B11136.170;40819 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-201579) 16777216, degreeTerms% "09258 1;09263 -1;18914 -1;19776 -1;20968 -1;21053 -1;26670 -1;27138 -1;31036 -1;31203 -1;26681 -1;27150 -1;31048 -1;31213 -1;35661 -1;36927 -1;38041 -1;38082 -1;34996 -1;35322 -1;35933 -1;36067 -1;39288 -1;39379 -1;40027 -1;40132 -1;39299 -1;39390 -1;40039 -1;40144 -1;40568 -1;40609 -1;40743 -1;40819 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09263 B11136.139;18914 B11136.172;19776 B11136.141;20968 B11136.173;21053 B11136.143;26670 B11136.174;27138 B11136.145;31036 B11136.175;31203 B11136.147;26681 B11136.176;27150 B11136.149;31048 B11136.177;31213 B11136.151;35661 B11136.178;36927 B11136.153;38041 B11136.179;38082 B11136.155;34996 B11136.180;35322 B11136.157;35933 B11136.181;36067 B11136.159;39288 B11136.182;39379 B11136.161;40027 B11136.183;40132 B11136.163;39299 B11136.184;39390 B11136.165;40039 B11136.185;40144 B11136.167;40568 B11136.186;40609 B11136.169;40743 B11136.187;40819 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1640785) 33554432, degreeTerms% "09258 1;09262 -1;19345 -1;19815 -1;20968 -1;21053 -1;26843 -1;27201 -1;31036 -1;31203 -1;26864 -1;27213 -1;31048 -1;31213 -1;36867 -1;36968 -1;38041 -1;38082 -1;35210 -1;35371 -1;35933 -1;36067 -1;39455 -1;39546 -1;40027 -1;40132 -1;39466 -1;39557 -1;40039 -1;40144 -1;40641 -1;40678 -1;40743 -1;40819 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09262 B11136.139;19345 B11136.188;19815 B11136.142;20968 B11136.173;21053 B11136.143;26843 B11136.189;27201 B11136.218;31036 B11136.175;31203 B11136.147;26864 B11136.190;27213 B11136.219;31048 B11136.177;31213 B11136.151;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B11136.155;35210 B11136.192;35371 B11136.158;35933 B11136.181;36067 B11136.159;39455 B11136.193;39546 B11136.162;40027 B11136.183;40132 B11136.163;39466 B11136.194;39557 B11136.166;40039 B11136.185;40144 B11136.167;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-224769) 8388608, degreeTerms% "09258 1;09261 -1;22549 -1;23016 -1;26670 -1;27138 -1;26843 -1;27201 -1;31036 -1;31203 -1;28921 -1;30591 -1;35661 -1;36927 -1;36867 -1;36968 -1;38041 -1;38082 -1;38506 -1;38563 -1;39288 -1;39379 -1;39455 -1;39546 -1;40027 -1;40132 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40678 -1;40743 -1;40819 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09261 B11136.139;22549 B11136.225;23016 B11136.144;26670 B11136.174;27138 B11136.145;26843 B11136.189;27201 B11136.218;31036 B11136.175;31203 B11136.147;28921 B11136.198;30591 B11136.152;35661 B11136.178;36927 B11136.153;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B11136.155;38506 B11136.211;38563 B11136.160;39288 B11136.182;39379 B11136.161;39455 B11136.193;39546 B11136.162;40027 B11136.183;40132 B11136.163;40382 B11136.200;40437 B11136.168;40568 B11136.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-541971) 33554432, degreeTerms% "09258 1;09260 -1;22568 -1;23039 -1;26681 -1;27150 -1;26864 -1;27213 -1;31048 -1;31213 -1;28921 -1;30591 -1;35661 -1;36927 -1;36867 -1;36968 -1;38041 -1;38082 -1;38518 -1;38573 -1;39299 -1;39390 -1;39466 -1;39557 -1;40039 -1;40144 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40678 -1;40743 -1;40819 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09260 B11136.139;22568 B11136.209;23039 B11136.148;26681 B11136.176;27150 B11136.149;26864 B11136.190;27213 B11136.219;31048 B11136.177;31213 B11136.151;28921 B11136.198;30591 B11136.152;35661 B11136.178;36927 B11136.153;36867 B11136.191;36968 B11136.208;38041 B11136.179;38082 B11136.155;38518 B11136.202;38573 B11136.164;39299 B11136.184;39390 B11136.165;39466 B11136.194;39557 B11136.166;40039 B11136.185;40144 B11136.167;40382 B11136.200;40437 B11136.168;40568 B11136.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09258 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1237559) 67108864, degreeTerms% "09258 1;09259 -1;34734 -1;34818 -1;34996 -1;35322 -1;35210 -1;35371 -1;35933 -1;36067 -1;38506 -1;38563 -1;39288 -1;39379 -1;39455 -1;39546 -1;40027 -1;40132 -1;38518 -1;38573 -1;39299 -1;39390 -1;39466 -1;39557 -1;40039 -1;40144 -1;40382 -1;40437 -1;40568 -1;40609 -1;40641 -1;40678 -1;40743 -1;40819 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09259 B11136.139;34734 B11136.201;34818 B11136.156;34996 B11136.180;35322 B11136.157;35210 B11136.192;35371 B11136.158;35933 B11136.181;36067 B11136.159;38506 B11136.211;38563 B11136.160;39288 B11136.182;39379 B11136.161;39455 B11136.193;39546 B11136.162;40027 B11136.183;40132 B11136.163;38518 B11136.202;38573 B11136.164;39299 B11136.184;39390 B11136.165;39466 B11136.194;39557 B11136.166;40039 B11136.185;40144 B11136.167;40382 B11136.200;40437 B11136.168;40568 B11136.186;40609 B11136.169;40641 B11136.195;40678 B11136.170;40743 B11136.187;40819 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5184117) 67108864, degreeTerms% "03633 1;03634 -1;09271 -1;11453 -1;11555 -1;11902 -1;13660 -1;15067 -1;15168 -1;15668 -1;13740 -1;15086 -1;15167 -1;15667 -1;15166 -1;15666 -1;15814 -1;15885 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03634 B11136.107;09271 B11136.231;11453 B11136.232;13740 B11136.116;15086 B11136.117;13660 B11136.134;15067 B11136.129;15166 B11136.233;15666 B11136.234;11555 B11136.138;11902 B11136.130;15167 B11136.203;15667 B11136.121;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B11136.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1358043) 67108864, degreeTerms% "03633 1;03639 -1;08536 -1;11453 -1;11452 -1;11902 -1;11451 -1;15067 -1;15085 -1;15668 -1;11450 -1;15086 -1;15066 -1;15667 -1;11901 -1;15666 -1;15664 -1;15885 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03639 B11136.107;08536 B11136.124;11450 B11136.109;11451 B11136.237;11901 B11136.111;11452 B11136.126;15066 B11136.113;15085 B11136.127;15664 B11136.115;11453 B11136.232;15086 B11136.117;15067 B11136.129;15666 B11136.234;11902 B11136.130;15667 B11136.121;15668 B11136.236;15885 B11136.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-46065) 4194304, degreeTerms% "03633 1;03635 -1;09269 -1;11555 -1;11452 -1;11902 -1;13738 -1;15168 -1;15085 -1;15668 -1;13658 -1;15167 -1;15066 -1;15667 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03635 B11136.107;09269 B11136.137;11452 B11136.126;13658 B11136.112;15066 B11136.113;13738 B11136.133;15085 B11136.127;15164 B11136.216;15664 B11136.115;11555 B11136.138;11902 B11136.130;15167 B11136.203;15667 B11136.121;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B11136.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1145465) 16777216, degreeTerms% "03633 1;03636 -1;09268 -1;13660 -1;11451 -1;15067 -1;13738 -1;15168 -1;15085 -1;15668 -1;11553 -1;15166 -1;11901 -1;15666 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03636 B11136.107;09268 B11136.238;11451 B11136.237;11553 B11136.110;11901 B11136.111;13738 B11136.133;15085 B11136.127;15164 B11136.216;15664 B11136.115;13660 B11136.134;15067 B11136.129;15166 B11136.233;15666 B11136.234;15168 B11136.235;15668 B11136.236;15814 B11136.204;15885 B11136.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03633 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-555305) 67108864, degreeTerms% "03633 1;03637 -1;09267 -1;13740 -1;11450 -1;15086 -1;13658 -1;15167 -1;15066 -1;15667 -1;11553 -1;15166 -1;11901 -1;15666 -1;15164 -1;15814 -1;15664 -1;15885 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03637 B11136.239;09267 B11136.108;11450 B11136.109;11553 B11136.110;11901 B11136.111;13658 B11136.112;15066 B11136.113;15164 B11136.216;15664 B11136.115;13740 B11136.116;15086 B11136.117;15166 B11136.233;15666 B11136.234;15167 B11136.203;15667 B11136.121;15814 B11136.204;15885 B11136.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-854877) 33554432, degreeTerms% "09265 1;09271 -1;17880 -1;19777 -1;19816 -1;21054 -1;23020 -1;27140 -1;27203 -1;31205 -1;23035 -1;27148 -1;27211 -1;31212 -1;30594 -1;36929 -1;36969 -1;38083 -1;34819 -1;35323 -1;35372 -1;36068 -1;38564 -1;39380 -1;39547 -1;40133 -1;38572 -1;39389 -1;39556 -1;40143 -1;40438 -1;40610 -1;40679 -1;40820 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09271 B11136.139;17880 B11136.140;19777 B11136.141;19816 B11136.142;21054 B11136.143;23020 B11136.144;27140 B11136.145;27203 B11136.218;31205 B11136.147;23035 B11136.148;27148 B11136.149;27211 B11136.219;31212 B11136.151;30594 B11136.152;36929 B11136.153;36969 B11136.208;38083 B11136.155;34819 B11136.156;35323 B11136.157;35372 B11136.158;36068 B11136.159;38564 B11136.160;39380 B11136.161;39547 B11136.162;40133 B11136.163;38572 B11136.164;39389 B11136.165;39556 B11136.166;40143 B11136.167;40438 B11136.168;40610 B11136.169;40679 B11136.170;40820 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1057447) 33554432, degreeTerms% "09265 1;09270 -1;18915 -1;19777 -1;20969 -1;21054 -1;26672 -1;27140 -1;31038 -1;31205 -1;26679 -1;27148 -1;31046 -1;31212 -1;35663 -1;36929 -1;38042 -1;38083 -1;34997 -1;35323 -1;35934 -1;36068 -1;39289 -1;39380 -1;40028 -1;40133 -1;39298 -1;39389 -1;40038 -1;40143 -1;40569 -1;40610 -1;40744 -1;40820 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09270 B11136.139;18915 B11136.172;19777 B11136.141;20969 B11136.173;21054 B11136.143;26672 B11136.174;27140 B11136.145;31038 B11136.175;31205 B11136.147;26679 B11136.176;27148 B11136.149;31046 B11136.177;31212 B11136.151;35663 B11136.178;36929 B11136.153;38042 B11136.179;38083 B11136.155;34997 B11136.180;35323 B11136.157;35934 B11136.181;36068 B11136.159;39289 B11136.182;39380 B11136.161;40028 B11136.183;40133 B11136.163;39298 B11136.184;39389 B11136.165;40038 B11136.185;40143 B11136.167;40569 B11136.186;40610 B11136.169;40744 B11136.187;40820 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-754627) 16777216, degreeTerms% "09265 1;09269 -1;19346 -1;19816 -1;20969 -1;21054 -1;26845 -1;27203 -1;31038 -1;31205 -1;26862 -1;27211 -1;31046 -1;31212 -1;36868 -1;36969 -1;38042 -1;38083 -1;35211 -1;35372 -1;35934 -1;36068 -1;39456 -1;39547 -1;40028 -1;40133 -1;39465 -1;39556 -1;40038 -1;40143 -1;40642 -1;40679 -1;40744 -1;40820 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09269 B11136.139;19346 B11136.188;19816 B11136.142;20969 B11136.173;21054 B11136.143;26845 B11136.189;27203 B11136.218;31038 B11136.175;31205 B11136.147;26862 B11136.190;27211 B11136.219;31046 B11136.177;31212 B11136.151;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B11136.155;35211 B11136.192;35372 B11136.158;35934 B11136.181;36068 B11136.159;39456 B11136.193;39547 B11136.162;40028 B11136.183;40133 B11136.163;39465 B11136.194;39556 B11136.166;40038 B11136.185;40143 B11136.167;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-157555) 8388608, degreeTerms% "09265 1;09268 -1;22552 -1;23020 -1;26672 -1;27140 -1;26845 -1;27203 -1;31038 -1;31205 -1;28925 -1;30594 -1;35663 -1;36929 -1;36868 -1;36969 -1;38042 -1;38083 -1;38510 -1;38564 -1;39289 -1;39380 -1;39456 -1;39547 -1;40028 -1;40133 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;40679 -1;40744 -1;40820 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09268 B11136.139;22552 B11136.197;23020 B11136.144;26672 B11136.174;27140 B11136.145;26845 B11136.189;27203 B11136.218;31038 B11136.175;31205 B11136.147;28925 B11136.198;30594 B11136.152;35663 B11136.178;36929 B11136.153;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B11136.155;38510 B11136.211;38564 B11136.160;39289 B11136.182;39380 B11136.161;39456 B11136.193;39547 B11136.162;40028 B11136.183;40133 B11136.163;40383 B11136.200;40438 B11136.168;40569 B11136.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1654841) 67108864, degreeTerms% "09265 1;09267 -1;22564 -1;23035 -1;26679 -1;27148 -1;26862 -1;27211 -1;31046 -1;31212 -1;28925 -1;30594 -1;35663 -1;36929 -1;36868 -1;36969 -1;38042 -1;38083 -1;38517 -1;38572 -1;39298 -1;39389 -1;39465 -1;39556 -1;40038 -1;40143 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;40679 -1;40744 -1;40820 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09267 B11136.139;22564 B11136.209;23035 B11136.148;26679 B11136.176;27148 B11136.149;26862 B11136.190;27211 B11136.219;31046 B11136.177;31212 B11136.151;28925 B11136.198;30594 B11136.152;35663 B11136.178;36929 B11136.153;36868 B11136.191;36969 B11136.208;38042 B11136.179;38083 B11136.155;38517 B11136.230;38572 B11136.164;39298 B11136.184;39389 B11136.165;39465 B11136.194;39556 B11136.166;40038 B11136.185;40143 B11136.167;40383 B11136.200;40438 B11136.168;40569 B11136.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09265 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (241663) 33554432, degreeTerms% "09265 1;09266 -1;34735 -1;34819 -1;34997 -1;35323 -1;35211 -1;35372 -1;35934 -1;36068 -1;38510 -1;38564 -1;39289 -1;39380 -1;39456 -1;39547 -1;40028 -1;40133 -1;38517 -1;38572 -1;39298 -1;39389 -1;39465 -1;39556 -1;40038 -1;40143 -1;40383 -1;40438 -1;40569 -1;40610 -1;40642 -1;40679 -1;40744 -1;40820 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09266 B11136.139;34735 B11136.201;34819 B11136.156;34997 B11136.180;35323 B11136.157;35211 B11136.192;35372 B11136.158;35934 B11136.181;36068 B11136.159;38510 B11136.211;38564 B11136.160;39289 B11136.182;39380 B11136.161;39456 B11136.193;39547 B11136.162;40028 B11136.183;40133 B11136.163;38517 B11136.230;38572 B11136.164;39298 B11136.184;39389 B11136.165;39465 B11136.194;39556 B11136.166;40038 B11136.185;40143 B11136.167;40383 B11136.200;40438 B11136.168;40569 B11136.186;40610 B11136.169;40642 B11136.195;40679 B11136.170;40744 B11136.187;40820 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-572807) 16777216, degreeTerms% "09272 1;09277 -1;17881 -1;19784 -1;19826 -1;21055 -1;23048 -2;27160 -2;27218 -2;31215 -2;30610 -1;36937 -1;36973 -1;38084 -1;34806 -1;35309 -1;35360 -1;36052 -1;38574 -2;39391 -2;39560 -2;40145 -2;40439 -1;40611 -1;40682 -1;40821 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09277 B11136.139;17881 B11136.140;19784 B11136.141;19826 B11136.142;21055 B11136.143;23048 B11136.144;27160 B11136.145;27218 B11136.146;31215 B11136.147;23048 B11136.148;27160 B11136.149;27218 B11136.150;31215 B11136.151;30610 B11136.152;36937 B11136.153;36973 B11136.208;38084 B11136.155;34806 B11136.156;35309 B11136.157;35360 B11136.158;36052 B11136.159;38574 B11136.160;39391 B11136.161;39560 B11136.162;40145 B11136.163;38574 B11136.164;39391 B11136.165;39560 B11136.166;40145 B11136.167;40439 B11136.168;40611 B11136.169;40682 B11136.170;40821 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-243587) 16777216, degreeTerms% "09272 1;09276 -1;18916 -1;19784 -1;20971 -1;21055 -1;26682 -2;27160 -2;31050 -2;31215 -2;35670 -1;36937 -1;38043 -1;38084 -1;34990 -1;35309 -1;35918 -1;36052 -1;39300 -2;39391 -2;40040 -2;40145 -2;40570 -1;40611 -1;40745 -1;40821 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09276 B11136.139;18916 B11136.172;19784 B11136.141;20971 B11136.173;21055 B11136.143;26682 B11136.174;27160 B11136.145;31050 B11136.175;31215 B11136.147;26682 B11136.176;27160 B11136.149;31050 B11136.177;31215 B11136.151;35670 B11136.178;36937 B11136.153;38043 B11136.179;38084 B11136.155;34990 B11136.180;35309 B11136.157;35918 B11136.181;36052 B11136.159;39300 B11136.182;39391 B11136.161;40040 B11136.183;40145 B11136.163;39300 B11136.184;39391 B11136.165;40040 B11136.185;40145 B11136.167;40570 B11136.186;40611 B11136.169;40745 B11136.187;40821 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2244483) 67108864, degreeTerms% "09272 1;09275 -1;19350 -1;19826 -1;20971 -1;21055 -1;26869 -2;27218 -2;31050 -2;31215 -2;36882 -1;36973 -1;38043 -1;38084 -1;35202 -1;35360 -1;35918 -1;36052 -1;39469 -2;39560 -2;40040 -2;40145 -2;40645 -1;40682 -1;40745 -1;40821 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09275 B11136.139;19350 B11136.188;19826 B11136.142;20971 B11136.173;21055 B11136.143;26869 B11136.189;27218 B11136.146;31050 B11136.175;31215 B11136.147;26869 B11136.190;27218 B11136.150;31050 B11136.177;31215 B11136.151;36882 B11136.191;36973 B11136.208;38043 B11136.179;38084 B11136.155;35202 B11136.192;35360 B11136.158;35918 B11136.181;36052 B11136.159;39469 B11136.193;39560 B11136.162;40040 B11136.183;40145 B11136.163;39469 B11136.194;39560 B11136.166;40040 B11136.185;40145 B11136.167;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1455959) 67108864, degreeTerms% "09272 1;09274 -1;22569 -1;23048 -1;26682 -1;27160 -1;26869 -1;27218 -1;31050 -1;31215 -1;28954 -1;30610 -1;35670 -1;36937 -1;36882 -1;36973 -1;38043 -1;38084 -1;38519 -1;38574 -1;39300 -1;39391 -1;39469 -1;39560 -1;40040 -1;40145 -1;40384 -1;40439 -1;40570 -1;40611 -1;40645 -1;40682 -1;40745 -1;40821 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09274 B11136.196;22569 B11136.197;23048 B11136.144;26682 B11136.174;27160 B11136.145;26869 B11136.189;27218 B11136.146;31050 B11136.175;31215 B11136.147;28954 B11136.198;30610 B11136.152;35670 B11136.178;36937 B11136.153;36882 B11136.191;36973 B11136.208;38043 B11136.179;38084 B11136.155;38519 B11136.199;38574 B11136.160;39300 B11136.182;39391 B11136.161;39469 B11136.193;39560 B11136.162;40040 B11136.183;40145 B11136.163;40384 B11136.200;40439 B11136.168;40570 B11136.186;40611 B11136.169;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1455959) 67108864, degreeTerms% "09272 1;09274 -1;22569 -1;23048 -1;26682 -1;27160 -1;26869 -1;27218 -1;31050 -1;31215 -1;28954 -1;30610 -1;35670 -1;36937 -1;36882 -1;36973 -1;38043 -1;38084 -1;38519 -1;38574 -1;39300 -1;39391 -1;39469 -1;39560 -1;40040 -1;40145 -1;40384 -1;40439 -1;40570 -1;40611 -1;40645 -1;40682 -1;40745 -1;40821 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09272 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1749701) 33554432, degreeTerms% "09272 1;09273 -1;34723 -1;34806 -1;34990 -1;35309 -1;35202 -1;35360 -1;35918 -1;36052 -1;38519 -2;38574 -2;39300 -2;39391 -2;39469 -2;39560 -2;40040 -2;40145 -2;40384 -1;40439 -1;40570 -1;40611 -1;40645 -1;40682 -1;40745 -1;40821 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09273 B11136.139;34723 B11136.201;34806 B11136.156;34990 B11136.180;35309 B11136.157;35202 B11136.192;35360 B11136.158;35918 B11136.181;36052 B11136.159;38519 B11136.199;38574 B11136.160;39300 B11136.182;39391 B11136.161;39469 B11136.193;39560 B11136.162;40040 B11136.183;40145 B11136.163;38519 B11136.202;38574 B11136.164;39300 B11136.184;39391 B11136.165;39469 B11136.194;39560 B11136.166;40040 B11136.185;40145 B11136.167;40384 B11136.200;40439 B11136.168;40570 B11136.186;40611 B11136.169;40645 B11136.195;40682 B11136.170;40745 B11136.187;40821 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-583297) 33554432, degreeTerms% "09278 1;09283 -1;17883 -1;19785 -1;19827 -1;21056 -1;23052 -2;27162 -2;27219 -2;31216 -2;30614 -1;36940 -1;36974 -1;38086 -1;34809 -1;35311 -1;35362 -1;36054 -1;38577 -2;39395 -2;39564 -2;40150 -2;40442 -1;40613 -1;40684 -1;40822 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09283 B11136.139;17883 B11136.140;19785 B11136.141;19827 B11136.142;21056 B11136.143;23052 B11136.144;27162 B11136.145;27219 B11136.146;31216 B11136.147;23052 B11136.148;27162 B11136.149;27219 B11136.150;31216 B11136.151;30614 B11136.152;36940 B11136.153;36974 B11136.154;38086 B11136.155;34809 B11136.156;35311 B11136.157;35362 B11136.158;36054 B11136.159;38577 B11136.160;39395 B11136.161;39564 B11136.162;40150 B11136.163;38577 B11136.164;39395 B11136.165;39564 B11136.166;40150 B11136.167;40442 B11136.168;40613 B11136.169;40684 B11136.170;40822 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-358269) 16777216, degreeTerms% "09278 1;09282 -1;18897 -1;19785 -1;20972 -1;21056 -1;26684 -2;27162 -2;31051 -2;31216 -2;35659 -1;36940 -1;38044 -1;38086 -1;34972 -1;35311 -1;35920 -1;36054 -1;39304 -2;39395 -2;40045 -2;40150 -2;40572 -1;40613 -1;40746 -1;40822 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09282 B11136.139;18897 B11136.172;19785 B11136.141;20972 B11136.173;21056 B11136.143;26684 B11136.174;27162 B11136.145;31051 B11136.175;31216 B11136.147;26684 B11136.176;27162 B11136.149;31051 B11136.177;31216 B11136.151;35659 B11136.178;36940 B11136.153;38044 B11136.179;38086 B11136.155;34972 B11136.180;35311 B11136.157;35920 B11136.181;36054 B11136.159;39304 B11136.182;39395 B11136.161;40045 B11136.183;40150 B11136.163;39304 B11136.184;39395 B11136.165;40045 B11136.185;40150 B11136.167;40572 B11136.186;40613 B11136.169;40746 B11136.187;40822 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (60155) 33554432, degreeTerms% "09278 1;09281 -1;19340 -1;19827 -1;20972 -1;21056 -1;26871 -2;27219 -2;31051 -2;31216 -2;36884 -1;36974 -1;38044 -1;38086 -1;35198 -1;35362 -1;35920 -1;36054 -1;39473 -2;39564 -2;40045 -2;40150 -2;40647 -1;40684 -1;40746 -1;40822 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09281 B11136.139;19340 B11136.223;19827 B11136.142;20972 B11136.173;21056 B11136.143;26871 B11136.189;27219 B11136.146;31051 B11136.175;31216 B11136.147;26871 B11136.190;27219 B11136.150;31051 B11136.177;31216 B11136.151;36884 B11136.191;36974 B11136.154;38044 B11136.179;38086 B11136.155;35198 B11136.224;35362 B11136.158;35920 B11136.181;36054 B11136.159;39473 B11136.193;39564 B11136.162;40045 B11136.183;40150 B11136.163;39473 B11136.194;39564 B11136.166;40045 B11136.185;40150 B11136.167;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-570601) 33554432, degreeTerms% "09278 1;09280 -1;22571 -1;23052 -1;26684 -1;27162 -1;26871 -1;27219 -1;31051 -1;31216 -1;28955 -1;30614 -1;35659 -1;36940 -1;36884 -1;36974 -1;38044 -1;38086 -1;38522 -1;38577 -1;39304 -1;39395 -1;39473 -1;39564 -1;40045 -1;40150 -1;40387 -1;40442 -1;40572 -1;40613 -1;40647 -1;40684 -1;40746 -1;40822 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09280 B11136.196;22571 B11136.197;23052 B11136.144;26684 B11136.174;27162 B11136.145;26871 B11136.189;27219 B11136.146;31051 B11136.175;31216 B11136.147;28955 B11136.198;30614 B11136.152;35659 B11136.178;36940 B11136.153;36884 B11136.191;36974 B11136.154;38044 B11136.179;38086 B11136.155;38522 B11136.199;38577 B11136.160;39304 B11136.182;39395 B11136.161;39473 B11136.193;39564 B11136.162;40045 B11136.183;40150 B11136.163;40387 B11136.200;40442 B11136.168;40572 B11136.186;40613 B11136.169;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-570601) 33554432, degreeTerms% "09278 1;09280 -1;22571 -1;23052 -1;26684 -1;27162 -1;26871 -1;27219 -1;31051 -1;31216 -1;28955 -1;30614 -1;35659 -1;36940 -1;36884 -1;36974 -1;38044 -1;38086 -1;38522 -1;38577 -1;39304 -1;39395 -1;39473 -1;39564 -1;40045 -1;40150 -1;40387 -1;40442 -1;40572 -1;40613 -1;40647 -1;40684 -1;40746 -1;40822 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09278 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-151635) 4194304, degreeTerms% "09278 1;09279 -1;34725 -1;34809 -1;34972 -1;35311 -1;35198 -1;35362 -1;35920 -1;36054 -1;38522 -2;38577 -2;39304 -2;39395 -2;39473 -2;39564 -2;40045 -2;40150 -2;40387 -1;40442 -1;40572 -1;40613 -1;40647 -1;40684 -1;40746 -1;40822 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09279 B11136.139;34725 B11136.201;34809 B11136.156;34972 B11136.180;35311 B11136.157;35198 B11136.224;35362 B11136.158;35920 B11136.181;36054 B11136.159;38522 B11136.199;38577 B11136.160;39304 B11136.182;39395 B11136.161;39473 B11136.193;39564 B11136.162;40045 B11136.183;40150 B11136.163;38522 B11136.202;38577 B11136.164;39304 B11136.184;39395 B11136.165;39473 B11136.194;39564 B11136.166;40045 B11136.185;40150 B11136.167;40387 B11136.200;40442 B11136.168;40572 B11136.186;40613 B11136.169;40647 B11136.195;40684 B11136.170;40746 B11136.187;40822 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1998009) 67108864, degreeTerms% "09284 1;09290 -1;17884 -1;19786 -1;19830 -1;21057 -1;23049 -1;27161 -1;27221 -1;31217 -1;23053 -1;27163 -1;27222 -1;31218 -1;30611 -1;36938 -1;36975 -1;38087 -1;34810 -1;35313 -1;35365 -1;36056 -1;38578 -1;39396 -1;39567 -1;40151 -1;38579 -1;39397 -1;39568 -1;40152 -1;40443 -1;40614 -1;40686 -1;40823 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09290 B11136.139;17884 B11136.140;19786 B11136.141;19830 B11136.142;21057 B11136.143;23049 B11136.144;27161 B11136.145;27221 B11136.146;31217 B11136.147;23053 B11136.148;27163 B11136.149;27222 B11136.150;31218 B11136.151;30611 B11136.152;36938 B11136.153;36975 B11136.208;38087 B11136.155;34810 B11136.156;35313 B11136.157;35365 B11136.158;36056 B11136.159;38578 B11136.160;39396 B11136.161;39567 B11136.162;40151 B11136.163;38579 B11136.164;39397 B11136.165;39568 B11136.166;40152 B11136.167;40443 B11136.168;40614 B11136.169;40686 B11136.170;40823 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-773439) 67108864, degreeTerms% "09284 1;09289 -1;18904 -1;19786 -1;20973 -1;21057 -1;26683 -1;27161 -1;31052 -1;31217 -1;26685 -1;27163 -1;31054 -1;31218 -1;35648 -1;36938 -1;38045 -1;38087 -1;34984 -1;35313 -1;35922 -1;36056 -1;39305 -1;39396 -1;40046 -1;40151 -1;39306 -1;39397 -1;40047 -1;40152 -1;40573 -1;40614 -1;40747 -1;40823 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09289 B11136.139;18904 B11136.172;19786 B11136.141;20973 B11136.173;21057 B11136.143;26683 B11136.174;27161 B11136.145;31052 B11136.175;31217 B11136.147;26685 B11136.176;27163 B11136.149;31054 B11136.177;31218 B11136.151;35648 B11136.178;36938 B11136.153;38045 B11136.179;38087 B11136.155;34984 B11136.180;35313 B11136.157;35922 B11136.181;36056 B11136.159;39305 B11136.182;39396 B11136.161;40046 B11136.183;40151 B11136.163;39306 B11136.184;39397 B11136.165;40047 B11136.185;40152 B11136.167;40573 B11136.186;40614 B11136.169;40747 B11136.187;40823 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1109379) 67108864, degreeTerms% "09284 1;09288 -1;19352 -1;19830 -1;20973 -1;21057 -1;26874 -1;27221 -1;31052 -1;31217 -1;26876 -1;27222 -1;31054 -1;31218 -1;36886 -1;36975 -1;38045 -1;38087 -1;35206 -1;35365 -1;35922 -1;36056 -1;39476 -1;39567 -1;40046 -1;40151 -1;39477 -1;39568 -1;40047 -1;40152 -1;40649 -1;40686 -1;40747 -1;40823 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09288 B11136.139;19352 B11136.188;19830 B11136.142;20973 B11136.173;21057 B11136.143;26874 B11136.189;27221 B11136.146;31052 B11136.175;31217 B11136.147;26876 B11136.190;27222 B11136.150;31054 B11136.177;31218 B11136.151;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B11136.155;35206 B11136.192;35365 B11136.158;35922 B11136.181;36056 B11136.159;39476 B11136.193;39567 B11136.162;40046 B11136.183;40151 B11136.163;39477 B11136.194;39568 B11136.166;40047 B11136.185;40152 B11136.167;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-241621) 16777216, degreeTerms% "09284 1;09287 -1;22558 -1;23049 -1;26683 -1;27161 -1;26874 -1;27221 -1;31052 -1;31217 -1;28937 -1;30611 -1;35648 -1;36938 -1;36886 -1;36975 -1;38045 -1;38087 -1;38498 -1;38578 -1;39305 -1;39396 -1;39476 -1;39567 -1;40046 -1;40151 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;40686 -1;40747 -1;40823 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09287 B11136.139;22558 B11136.225;23049 B11136.144;26683 B11136.174;27161 B11136.145;26874 B11136.189;27221 B11136.146;31052 B11136.175;31217 B11136.147;28937 B11136.198;30611 B11136.152;35648 B11136.178;36938 B11136.153;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B11136.155;38498 B11136.211;38578 B11136.160;39305 B11136.182;39396 B11136.161;39476 B11136.193;39567 B11136.162;40046 B11136.183;40151 B11136.163;40388 B11136.200;40443 B11136.168;40573 B11136.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1001021) 33554432, degreeTerms% "09284 1;09286 -1;22572 -1;23053 -1;26685 -1;27163 -1;26876 -1;27222 -1;31054 -1;31218 -1;28937 -1;30611 -1;35648 -1;36938 -1;36886 -1;36975 -1;38045 -1;38087 -1;38523 -1;38579 -1;39306 -1;39397 -1;39477 -1;39568 -1;40047 -1;40152 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;40686 -1;40747 -1;40823 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09286 B11136.139;22572 B11136.209;23053 B11136.148;26685 B11136.176;27163 B11136.149;26876 B11136.190;27222 B11136.150;31054 B11136.177;31218 B11136.151;28937 B11136.198;30611 B11136.152;35648 B11136.178;36938 B11136.153;36886 B11136.191;36975 B11136.208;38045 B11136.179;38087 B11136.155;38523 B11136.202;38579 B11136.164;39306 B11136.184;39397 B11136.165;39477 B11136.194;39568 B11136.166;40047 B11136.185;40152 B11136.167;40388 B11136.200;40443 B11136.168;40573 B11136.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09284 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-252509) 8388608, degreeTerms% "09284 1;09285 -1;34726 -1;34810 -1;34984 -1;35313 -1;35206 -1;35365 -1;35922 -1;36056 -1;38498 -1;38578 -1;39305 -1;39396 -1;39476 -1;39567 -1;40046 -1;40151 -1;38523 -1;38579 -1;39306 -1;39397 -1;39477 -1;39568 -1;40047 -1;40152 -1;40388 -1;40443 -1;40573 -1;40614 -1;40649 -1;40686 -1;40747 -1;40823 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09285 B11136.139;34726 B11136.201;34810 B11136.156;34984 B11136.180;35313 B11136.157;35206 B11136.192;35365 B11136.158;35922 B11136.181;36056 B11136.159;38498 B11136.211;38578 B11136.160;39305 B11136.182;39396 B11136.161;39476 B11136.193;39567 B11136.162;40046 B11136.183;40151 B11136.163;38523 B11136.202;38579 B11136.164;39306 B11136.184;39397 B11136.165;39477 B11136.194;39568 B11136.166;40047 B11136.185;40152 B11136.167;40388 B11136.200;40443 B11136.168;40573 B11136.186;40614 B11136.169;40649 B11136.195;40686 B11136.170;40747 B11136.187;40823 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-633473) 8388608, degreeTerms% "09291 1;09297 -1;17885 -1;19788 -1;19828 -1;21058 -1;23050 -1;27165 -1;27219 -1;31219 -1;23054 -1;27167 -1;27220 -1;31220 -1;30612 -1;36942 -1;36974 -1;38088 -1;34811 -1;35314 -1;35364 -1;36058 -1;38580 -1;39398 -1;39565 -1;40153 -1;38581 -1;39399 -1;39566 -1;40154 -1;40444 -1;40615 -1;40685 -1;40824 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09297 B11136.139;17885 B11136.140;19788 B11136.141;19828 B11136.142;21058 B11136.143;23050 B11136.144;27165 B11136.145;27219 B11136.218;31219 B11136.147;23054 B11136.148;27167 B11136.149;27220 B11136.219;31220 B11136.151;30612 B11136.152;36942 B11136.153;36974 B11136.208;38088 B11136.155;34811 B11136.156;35314 B11136.157;35364 B11136.158;36058 B11136.159;38580 B11136.160;39398 B11136.161;39565 B11136.162;40153 B11136.163;38581 B11136.164;39399 B11136.165;39566 B11136.166;40154 B11136.167;40444 B11136.168;40615 B11136.169;40685 B11136.170;40824 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5172391) 67108864, degreeTerms% "09291 1;09296 -1;18917 -1;19788 -1;20975 -1;21058 -1;26687 -1;27165 -1;31055 -1;31219 -1;26689 -1;27167 -1;31057 -1;31220 -1;35669 -1;36942 -1;38047 -1;38088 -1;34992 -1;35314 -1;35924 -1;36058 -1;39307 -1;39398 -1;40048 -1;40153 -1;39308 -1;39399 -1;40049 -1;40154 -1;40574 -1;40615 -1;40748 -1;40824 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09296 B11136.139;18917 B11136.172;19788 B11136.141;20975 B11136.173;21058 B11136.143;26687 B11136.174;27165 B11136.145;31055 B11136.175;31219 B11136.147;26689 B11136.176;27167 B11136.149;31057 B11136.177;31220 B11136.151;35669 B11136.178;36942 B11136.153;38047 B11136.179;38088 B11136.155;34992 B11136.180;35314 B11136.157;35924 B11136.181;36058 B11136.159;39307 B11136.182;39398 B11136.161;40048 B11136.183;40153 B11136.163;39308 B11136.184;39399 B11136.165;40049 B11136.185;40154 B11136.167;40574 B11136.186;40615 B11136.169;40748 B11136.187;40824 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7241079) 67108864, degreeTerms% "09291 1;09295 -1;19347 -1;19828 -1;20975 -1;21058 -1;26870 -1;27219 -1;31055 -1;31219 -1;26872 -1;27220 -1;31057 -1;31220 -1;36883 -1;36974 -1;38047 -1;38088 -1;35205 -1;35364 -1;35924 -1;36058 -1;39474 -1;39565 -1;40048 -1;40153 -1;39475 -1;39566 -1;40049 -1;40154 -1;40648 -1;40685 -1;40748 -1;40824 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09295 B11136.139;19347 B11136.223;19828 B11136.142;20975 B11136.173;21058 B11136.143;26870 B11136.189;27219 B11136.218;31055 B11136.175;31219 B11136.147;26872 B11136.190;27220 B11136.219;31057 B11136.177;31220 B11136.151;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B11136.155;35205 B11136.192;35364 B11136.158;35924 B11136.181;36058 B11136.159;39474 B11136.193;39565 B11136.162;40048 B11136.183;40153 B11136.163;39475 B11136.194;39566 B11136.166;40049 B11136.185;40154 B11136.167;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-126155) 8388608, degreeTerms% "09291 1;09294 -1;22565 -1;23050 -1;26687 -1;27165 -1;26870 -1;27219 -1;31055 -1;31219 -1;28944 -1;30612 -1;35669 -1;36942 -1;36883 -1;36974 -1;38047 -1;38088 -1;38513 -1;38580 -1;39307 -1;39398 -1;39474 -1;39565 -1;40048 -1;40153 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;40685 -1;40748 -1;40824 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09294 B11136.139;22565 B11136.225;23050 B11136.144;26687 B11136.174;27165 B11136.145;26870 B11136.189;27219 B11136.218;31055 B11136.175;31219 B11136.147;28944 B11136.198;30612 B11136.152;35669 B11136.178;36942 B11136.153;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B11136.155;38513 B11136.211;38580 B11136.160;39307 B11136.182;39398 B11136.161;39474 B11136.193;39565 B11136.162;40048 B11136.183;40153 B11136.163;40389 B11136.200;40444 B11136.168;40574 B11136.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-112917) 4194304, degreeTerms% "09291 1;09293 -1;22573 -1;23054 -1;26689 -1;27167 -1;26872 -1;27220 -1;31057 -1;31220 -1;28944 -1;30612 -1;35669 -1;36942 -1;36883 -1;36974 -1;38047 -1;38088 -1;38524 -1;38581 -1;39308 -1;39399 -1;39475 -1;39566 -1;40049 -1;40154 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;40685 -1;40748 -1;40824 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09293 B11136.139;22573 B11136.209;23054 B11136.148;26689 B11136.176;27167 B11136.149;26872 B11136.190;27220 B11136.219;31057 B11136.177;31220 B11136.151;28944 B11136.198;30612 B11136.152;35669 B11136.178;36942 B11136.153;36883 B11136.191;36974 B11136.208;38047 B11136.179;38088 B11136.155;38524 B11136.202;38581 B11136.164;39308 B11136.184;39399 B11136.165;39475 B11136.194;39566 B11136.166;40049 B11136.185;40154 B11136.167;40389 B11136.200;40444 B11136.168;40574 B11136.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09291 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3090063) 67108864, degreeTerms% "09291 1;09292 -1;34727 -1;34811 -1;34992 -1;35314 -1;35205 -1;35364 -1;35924 -1;36058 -1;38513 -1;38580 -1;39307 -1;39398 -1;39474 -1;39565 -1;40048 -1;40153 -1;38524 -1;38581 -1;39308 -1;39399 -1;39475 -1;39566 -1;40049 -1;40154 -1;40389 -1;40444 -1;40574 -1;40615 -1;40648 -1;40685 -1;40748 -1;40824 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09292 B11136.139;34727 B11136.201;34811 B11136.156;34992 B11136.180;35314 B11136.157;35205 B11136.192;35364 B11136.158;35924 B11136.181;36058 B11136.159;38513 B11136.211;38580 B11136.160;39307 B11136.182;39398 B11136.161;39474 B11136.193;39565 B11136.162;40048 B11136.183;40153 B11136.163;38524 B11136.202;38581 B11136.164;39308 B11136.184;39399 B11136.165;39475 B11136.194;39566 B11136.166;40049 B11136.185;40154 B11136.167;40389 B11136.200;40444 B11136.168;40574 B11136.186;40615 B11136.169;40648 B11136.195;40685 B11136.170;40748 B11136.187;40824 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1959629) 67108864, degreeTerms% "03524 1;03526 -1;09303 -1;11305 -1;11485 -1;11834 -1;13808 -2;14960 -2;15131 -2;15512 -2;15253 -1;15611 -1;15800 -1;15834 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03526 B11136.107;09303 B11136.132;11305 B11136.125;11485 B11136.110;11834 B11136.111;13808 B11136.133;14960 B11136.127;15131 B11136.114;15512 B11136.115;13808 B11136.134;14960 B11136.129;15131 B11136.118;15512 B11136.119;15253 B11136.135;15611 B11136.240;15800 B11136.122;15834 B11136.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-762233) 67108864, degreeTerms% "03524 1;03533 -1;08481 -1;11305 -1;11259 -1;11834 -1;11342 -2;14960 -2;14883 -2;15512 -2;11860 -1;15611 -1;15566 -1;15834 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03533 B11136.107;08481 B11136.124;11259 B11136.109;11305 B11136.125;11834 B11136.111;11342 B11136.126;14883 B11136.113;14960 B11136.127;15512 B11136.115;11342 B11136.128;14883 B11136.117;14960 B11136.129;15512 B11136.119;11860 B11136.241;15566 B11136.121;15611 B11136.240;15834 B11136.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-171435) 8388608, degreeTerms% "03524 1;03529 -1;09181 -1;11485 -1;11259 -1;11834 -1;13664 -2;15131 -2;14883 -2;15512 -2;15241 -1;15800 -1;15566 -1;15834 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03529 B11136.107;09181 B11136.108;11259 B11136.109;11485 B11136.110;11834 B11136.111;13664 B11136.112;14883 B11136.113;15131 B11136.114;15512 B11136.115;13664 B11136.116;14883 B11136.117;15131 B11136.118;15512 B11136.119;15241 B11136.120;15566 B11136.121;15800 B11136.122;15834 B11136.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03524 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-645809) 33554432, degreeTerms% "03524 1;03525 -1;09320 -1;13808 -1;11342 -1;14960 -1;13664 -1;15131 -1;14883 -1;15512 -1;11597 -1;15253 -1;11860 -1;15611 -1;15241 -1;15800 -1;15566 -1;15834 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03525 B11136.136;09320 B11136.137;11342 B11136.126;13664 B11136.112;14883 B11136.113;13808 B11136.133;14960 B11136.127;15131 B11136.114;15512 B11136.115;11597 B11136.138;11860 B11136.241;15241 B11136.120;15566 B11136.121;15253 B11136.135;15611 B11136.240;15800 B11136.122;15834 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-645809) 33554432, degreeTerms% "03524 1;03525 -1;09320 -1;13808 -1;11342 -1;14960 -1;13664 -1;15131 -1;14883 -1;15512 -1;11597 -1;15253 -1;11860 -1;15611 -1;15241 -1;15800 -1;15566 -1;15834 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2049867) 67108864, degreeTerms% "09298 1;09303 -1;17886 -1;19789 -1;19831 -1;21059 -1;23070 -2;27175 -2;27223 -2;31222 -2;30630 -1;36955 -1;36976 -1;38093 -1;34821 -1;35325 -1;35376 -1;36070 -1;38595 -2;39421 -2;39590 -2;40185 -2;40457 -1;40616 -1;40687 -1;40825 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09303 B11136.139;17886 B11136.140;19789 B11136.141;19831 B11136.142;21059 B11136.143;23070 B11136.144;27175 B11136.145;27223 B11136.146;31222 B11136.147;23070 B11136.148;27175 B11136.149;27223 B11136.150;31222 B11136.151;30630 B11136.152;36955 B11136.153;36976 B11136.154;38093 B11136.155;34821 B11136.156;35325 B11136.157;35376 B11136.158;36070 B11136.159;38595 B11136.160;39421 B11136.161;39590 B11136.162;40185 B11136.163;38595 B11136.164;39421 B11136.165;39590 B11136.166;40185 B11136.167;40457 B11136.168;40616 B11136.169;40687 B11136.170;40825 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3673) 262144, degreeTerms% "09298 1;09302 -1;18893 -1;19789 -1;20977 -1;21059 -1;26697 -2;27175 -2;31059 -2;31222 -2;35654 -1;36955 -1;38048 -1;38093 -1;34969 -1;35325 -1;35936 -1;36070 -1;39330 -2;39421 -2;40080 -2;40185 -2;40575 -1;40616 -1;40749 -1;40825 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09302 B11136.139;18893 B11136.172;19789 B11136.141;20977 B11136.173;21059 B11136.143;26697 B11136.174;27175 B11136.145;31059 B11136.175;31222 B11136.147;26697 B11136.176;27175 B11136.149;31059 B11136.177;31222 B11136.151;35654 B11136.178;36955 B11136.153;38048 B11136.179;38093 B11136.155;34969 B11136.180;35325 B11136.157;35936 B11136.181;36070 B11136.159;39330 B11136.182;39421 B11136.161;40080 B11136.183;40185 B11136.163;39330 B11136.184;39421 B11136.165;40080 B11136.185;40185 B11136.167;40575 B11136.186;40616 B11136.169;40749 B11136.187;40825 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1097397) 67108864, degreeTerms% "09298 1;09301 -1;19335 -1;19831 -1;20977 -1;21059 -1;26884 -2;27223 -2;31059 -2;31222 -2;36896 -1;36976 -1;38048 -1;38093 -1;35194 -1;35376 -1;35936 -1;36070 -1;39499 -2;39590 -2;40080 -2;40185 -2;40650 -1;40687 -1;40749 -1;40825 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09301 B11136.139;19335 B11136.223;19831 B11136.142;20977 B11136.173;21059 B11136.143;26884 B11136.189;27223 B11136.146;31059 B11136.175;31222 B11136.147;26884 B11136.190;27223 B11136.150;31059 B11136.177;31222 B11136.151;36896 B11136.191;36976 B11136.154;38048 B11136.179;38093 B11136.155;35194 B11136.224;35376 B11136.158;35936 B11136.181;36070 B11136.159;39499 B11136.193;39590 B11136.162;40080 B11136.183;40185 B11136.163;39499 B11136.194;39590 B11136.166;40080 B11136.185;40185 B11136.167;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-466427) 67108864, degreeTerms% "09298 1;09300 -1;22574 -1;23070 -1;26697 -1;27175 -1;26884 -1;27223 -1;31059 -1;31222 -1;28956 -1;30630 -1;35654 -1;36955 -1;36896 -1;36976 -1;38048 -1;38093 -1;38528 -1;38595 -1;39330 -1;39421 -1;39499 -1;39590 -1;40080 -1;40185 -1;40402 -1;40457 -1;40575 -1;40616 -1;40650 -1;40687 -1;40749 -1;40825 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09300 B11136.196;22574 B11136.197;23070 B11136.144;26697 B11136.174;27175 B11136.145;26884 B11136.189;27223 B11136.146;31059 B11136.175;31222 B11136.147;28956 B11136.198;30630 B11136.152;35654 B11136.178;36955 B11136.153;36896 B11136.191;36976 B11136.154;38048 B11136.179;38093 B11136.155;38528 B11136.199;38595 B11136.160;39330 B11136.182;39421 B11136.161;39499 B11136.193;39590 B11136.162;40080 B11136.183;40185 B11136.163;40402 B11136.200;40457 B11136.168;40575 B11136.186;40616 B11136.169;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-466427) 67108864, degreeTerms% "09298 1;09300 -1;22574 -1;23070 -1;26697 -1;27175 -1;26884 -1;27223 -1;31059 -1;31222 -1;28956 -1;30630 -1;35654 -1;36955 -1;36896 -1;36976 -1;38048 -1;38093 -1;38528 -1;38595 -1;39330 -1;39421 -1;39499 -1;39590 -1;40080 -1;40185 -1;40402 -1;40457 -1;40575 -1;40616 -1;40650 -1;40687 -1;40749 -1;40825 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09298 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-74895) 8388608, degreeTerms% "09298 1;09299 -1;34737 -1;34821 -1;34969 -1;35325 -1;35194 -1;35376 -1;35936 -1;36070 -1;38528 -2;38595 -2;39330 -2;39421 -2;39499 -2;39590 -2;40080 -2;40185 -2;40402 -1;40457 -1;40575 -1;40616 -1;40650 -1;40687 -1;40749 -1;40825 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09299 B11136.139;34737 B11136.201;34821 B11136.156;34969 B11136.180;35325 B11136.157;35194 B11136.224;35376 B11136.158;35936 B11136.181;36070 B11136.159;38528 B11136.199;38595 B11136.160;39330 B11136.182;39421 B11136.161;39499 B11136.193;39590 B11136.162;40080 B11136.183;40185 B11136.163;38528 B11136.202;38595 B11136.164;39330 B11136.184;39421 B11136.165;39499 B11136.194;39590 B11136.166;40080 B11136.185;40185 B11136.167;40402 B11136.200;40457 B11136.168;40575 B11136.186;40616 B11136.169;40650 B11136.195;40687 B11136.170;40749 B11136.187;40825 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11312
end
