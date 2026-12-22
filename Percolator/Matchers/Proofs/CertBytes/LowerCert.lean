import Percolator.Matchers.Proofs.CertBytes.LowerCert28

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.LowerCertificate

private def lnArr_0 : List LowerNode :=
  [ln_0, ln_1, ln_2, ln_3, ln_4, ln_5, ln_6, ln_7, ln_8, ln_9, ln_10, ln_11, ln_12, ln_13, ln_14, ln_15, ln_16,
  ln_17, ln_18, ln_19, ln_20, ln_21, ln_22, ln_23, ln_24, ln_25, ln_26, ln_27, ln_28, ln_29, ln_30, ln_31,
  ln_32, ln_33, ln_34, ln_35, ln_36, ln_37, ln_38, ln_39, ln_40, ln_41, ln_42, ln_43, ln_44, ln_45, ln_46,
  ln_47, ln_48, ln_49, ln_50, ln_51, ln_52, ln_53, ln_54, ln_55, ln_56, ln_57, ln_58, ln_59, ln_60, ln_61,
  ln_62, ln_63, ln_64, ln_65, ln_66, ln_67, ln_68, ln_69, ln_70, ln_71, ln_72, ln_73, ln_74, ln_75, ln_76,
  ln_77, ln_78, ln_79, ln_80, ln_81, ln_82, ln_83, ln_84, ln_85, ln_86, ln_87, ln_88, ln_89, ln_90, ln_91,
  ln_92, ln_93, ln_94, ln_95, ln_96, ln_97, ln_98, ln_99, ln_100, ln_101, ln_102, ln_103, ln_104, ln_105,
  ln_106, ln_107, ln_108, ln_109, ln_110, ln_111, ln_112, ln_113, ln_114, ln_115, ln_116, ln_117, ln_118,
  ln_119, ln_120, ln_121, ln_122, ln_123, ln_124, ln_125, ln_126, ln_127, ln_128, ln_129, ln_130, ln_131,
  ln_132, ln_133, ln_134, ln_135, ln_136, ln_137, ln_138, ln_139, ln_140, ln_141, ln_142, ln_143, ln_144,
  ln_145, ln_146, ln_147, ln_148, ln_149]

private def lnArr_1 : List LowerNode :=
  [ln_150, ln_151, ln_152, ln_153, ln_154, ln_155, ln_156, ln_157, ln_158, ln_159, ln_160, ln_161, ln_162,
  ln_163, ln_164, ln_165, ln_166, ln_167, ln_168, ln_169, ln_170, ln_171, ln_172, ln_173, ln_174, ln_175,
  ln_176, ln_177, ln_178, ln_179, ln_180, ln_181, ln_182, ln_183, ln_184, ln_185, ln_186, ln_187, ln_188,
  ln_189, ln_190, ln_191, ln_192, ln_193, ln_194, ln_195, ln_196, ln_197, ln_198, ln_199, ln_200, ln_201,
  ln_202, ln_203, ln_204, ln_205, ln_206, ln_207, ln_208, ln_209, ln_210, ln_211, ln_212, ln_213, ln_214,
  ln_215, ln_216, ln_217, ln_218, ln_219, ln_220, ln_221, ln_222, ln_223, ln_224, ln_225, ln_226, ln_227,
  ln_228, ln_229, ln_230, ln_231, ln_232, ln_233, ln_234, ln_235, ln_236, ln_237, ln_238, ln_239, ln_240,
  ln_241, ln_242, ln_243, ln_244, ln_245, ln_246, ln_247, ln_248, ln_249, ln_250, ln_251, ln_252, ln_253,
  ln_254, ln_255, ln_256, ln_257, ln_258, ln_259, ln_260, ln_261, ln_262, ln_263, ln_264, ln_265, ln_266,
  ln_267, ln_268, ln_269, ln_270, ln_271, ln_272, ln_273, ln_274, ln_275, ln_276, ln_277, ln_278, ln_279,
  ln_280, ln_281, ln_282, ln_283, ln_284, ln_285, ln_286, ln_287, ln_288, ln_289, ln_290, ln_291, ln_292,
  ln_293, ln_294, ln_295, ln_296, ln_297, ln_298, ln_299]

private def lnArr_2 : List LowerNode :=
  [ln_300, ln_301, ln_302, ln_303, ln_304, ln_305, ln_306, ln_307, ln_308, ln_309, ln_310, ln_311, ln_312,
  ln_313, ln_314, ln_315, ln_316, ln_317, ln_318, ln_319, ln_320, ln_321, ln_322, ln_323, ln_324, ln_325,
  ln_326, ln_327, ln_328, ln_329, ln_330, ln_331, ln_332, ln_333, ln_334, ln_335, ln_336, ln_337, ln_338,
  ln_339, ln_340, ln_341, ln_342, ln_343, ln_344, ln_345, ln_346, ln_347, ln_348, ln_349, ln_350, ln_351,
  ln_352, ln_353, ln_354, ln_355, ln_356, ln_357, ln_358, ln_359, ln_360, ln_361, ln_362, ln_363, ln_364,
  ln_365, ln_366, ln_367, ln_368, ln_369, ln_370, ln_371, ln_372, ln_373, ln_374, ln_375, ln_376, ln_377,
  ln_378, ln_379, ln_380, ln_381, ln_382, ln_383, ln_384, ln_385, ln_386, ln_387, ln_388, ln_389, ln_390,
  ln_391, ln_392, ln_393, ln_394, ln_395, ln_396, ln_397, ln_398, ln_399, ln_400, ln_401, ln_402, ln_403,
  ln_404, ln_405, ln_406, ln_407, ln_408, ln_409, ln_410, ln_411, ln_412, ln_413, ln_414, ln_415, ln_416,
  ln_417, ln_418, ln_419, ln_420, ln_421, ln_422, ln_423, ln_424, ln_425, ln_426, ln_427, ln_428, ln_429,
  ln_430, ln_431, ln_432, ln_433, ln_434, ln_435, ln_436, ln_437, ln_438, ln_439, ln_440, ln_441, ln_442,
  ln_443, ln_444, ln_445, ln_446, ln_447, ln_448, ln_449]

private def lnArr_3 : List LowerNode :=
  [ln_450, ln_451, ln_452, ln_453, ln_454, ln_455, ln_456, ln_457, ln_458, ln_459, ln_460, ln_461, ln_462,
  ln_463, ln_464, ln_465, ln_466, ln_467, ln_468, ln_469, ln_470, ln_471, ln_472, ln_473, ln_474, ln_475,
  ln_476, ln_477, ln_478, ln_479, ln_480, ln_481, ln_482, ln_483, ln_484, ln_485, ln_486, ln_487, ln_488,
  ln_489, ln_490, ln_491, ln_492, ln_493, ln_494, ln_495, ln_496, ln_497, ln_498, ln_499, ln_500, ln_501,
  ln_502, ln_503, ln_504, ln_505, ln_506, ln_507, ln_508, ln_509, ln_510, ln_511, ln_512, ln_513, ln_514,
  ln_515, ln_516, ln_517, ln_518, ln_519, ln_520, ln_521, ln_522, ln_523, ln_524, ln_525, ln_526, ln_527,
  ln_528, ln_529, ln_530, ln_531, ln_532, ln_533, ln_534, ln_535, ln_536, ln_537, ln_538, ln_539, ln_540,
  ln_541, ln_542, ln_543, ln_544, ln_545, ln_546, ln_547, ln_548, ln_549, ln_550, ln_551, ln_552, ln_553,
  ln_554, ln_555, ln_556, ln_557, ln_558, ln_559, ln_560, ln_561, ln_562, ln_563, ln_564, ln_565, ln_566,
  ln_567, ln_568, ln_569, ln_570, ln_571, ln_572, ln_573, ln_574, ln_575, ln_576, ln_577, ln_578, ln_579,
  ln_580, ln_581, ln_582, ln_583, ln_584, ln_585, ln_586, ln_587, ln_588, ln_589, ln_590, ln_591, ln_592,
  ln_593, ln_594, ln_595, ln_596, ln_597, ln_598, ln_599]

private def lnArr_4 : List LowerNode :=
  [ln_600, ln_601, ln_602, ln_603, ln_604, ln_605, ln_606, ln_607, ln_608, ln_609, ln_610, ln_611, ln_612,
  ln_613, ln_614, ln_615, ln_616, ln_617, ln_618, ln_619, ln_620, ln_621, ln_622, ln_623, ln_624, ln_625,
  ln_626, ln_627, ln_628, ln_629, ln_630, ln_631, ln_632, ln_633, ln_634, ln_635, ln_636, ln_637, ln_638,
  ln_639, ln_640, ln_641, ln_642, ln_643, ln_644, ln_645, ln_646, ln_647, ln_648, ln_649, ln_650, ln_651,
  ln_652, ln_653, ln_654, ln_655, ln_656, ln_657, ln_658, ln_659, ln_660, ln_661, ln_662, ln_663, ln_664,
  ln_665, ln_666, ln_667, ln_668, ln_669, ln_670, ln_671, ln_672, ln_673, ln_674, ln_675, ln_676, ln_677,
  ln_678, ln_679, ln_680, ln_681, ln_682, ln_683, ln_684, ln_685, ln_686, ln_687, ln_688, ln_689, ln_690,
  ln_691, ln_692, ln_693, ln_694, ln_695, ln_696, ln_697, ln_698, ln_699, ln_700, ln_701, ln_702, ln_703,
  ln_704, ln_705, ln_706, ln_707, ln_708, ln_709, ln_710, ln_711, ln_712, ln_713, ln_714, ln_715, ln_716,
  ln_717, ln_718, ln_719, ln_720, ln_721, ln_722, ln_723, ln_724, ln_725, ln_726, ln_727, ln_728, ln_729,
  ln_730, ln_731, ln_732, ln_733, ln_734, ln_735, ln_736, ln_737, ln_738, ln_739, ln_740, ln_741, ln_742,
  ln_743, ln_744, ln_745, ln_746, ln_747, ln_748, ln_749]

private def lnArr_5 : List LowerNode :=
  [ln_750, ln_751, ln_752, ln_753, ln_754, ln_755, ln_756, ln_757, ln_758, ln_759, ln_760, ln_761, ln_762,
  ln_763, ln_764, ln_765, ln_766, ln_767, ln_768, ln_769, ln_770, ln_771, ln_772, ln_773, ln_774, ln_775,
  ln_776, ln_777, ln_778, ln_779, ln_780, ln_781, ln_782, ln_783, ln_784, ln_785, ln_786, ln_787, ln_788,
  ln_789, ln_790, ln_791, ln_792, ln_793, ln_794, ln_795, ln_796, ln_797, ln_798, ln_799, ln_800, ln_801,
  ln_802, ln_803, ln_804, ln_805, ln_806, ln_807, ln_808, ln_809, ln_810, ln_811, ln_812, ln_813, ln_814,
  ln_815, ln_816, ln_817, ln_818, ln_819, ln_820, ln_821, ln_822, ln_823, ln_824, ln_825, ln_826, ln_827,
  ln_828, ln_829, ln_830, ln_831, ln_832, ln_833, ln_834, ln_835, ln_836, ln_837, ln_838, ln_839, ln_840,
  ln_841, ln_842, ln_843, ln_844, ln_845, ln_846, ln_847, ln_848, ln_849, ln_850, ln_851, ln_852, ln_853,
  ln_854, ln_855, ln_856, ln_857, ln_858, ln_859, ln_860, ln_861, ln_862, ln_863, ln_864, ln_865, ln_866,
  ln_867, ln_868, ln_869, ln_870, ln_871, ln_872, ln_873, ln_874, ln_875, ln_876, ln_877, ln_878, ln_879,
  ln_880, ln_881, ln_882, ln_883, ln_884, ln_885, ln_886, ln_887, ln_888, ln_889, ln_890, ln_891, ln_892,
  ln_893, ln_894, ln_895, ln_896, ln_897, ln_898, ln_899]

private def lnArr_6 : List LowerNode :=
  [ln_900, ln_901, ln_902, ln_903, ln_904, ln_905, ln_906, ln_907, ln_908, ln_909, ln_910, ln_911, ln_912,
  ln_913, ln_914, ln_915, ln_916, ln_917, ln_918, ln_919, ln_920, ln_921, ln_922, ln_923, ln_924, ln_925,
  ln_926, ln_927, ln_928, ln_929, ln_930, ln_931, ln_932, ln_933, ln_934, ln_935, ln_936, ln_937, ln_938,
  ln_939, ln_940, ln_941, ln_942, ln_943, ln_944, ln_945, ln_946, ln_947, ln_948, ln_949, ln_950, ln_951,
  ln_952, ln_953, ln_954, ln_955, ln_956, ln_957, ln_958, ln_959, ln_960, ln_961, ln_962, ln_963, ln_964,
  ln_965, ln_966, ln_967, ln_968, ln_969, ln_970, ln_971, ln_972, ln_973, ln_974, ln_975, ln_976, ln_977,
  ln_978, ln_979, ln_980, ln_981, ln_982, ln_983, ln_984, ln_985, ln_986, ln_987, ln_988, ln_989, ln_990,
  ln_991, ln_992, ln_993, ln_994, ln_995, ln_996, ln_997, ln_998, ln_999, ln_1000, ln_1001, ln_1002, ln_1003,
  ln_1004, ln_1005, ln_1006, ln_1007, ln_1008, ln_1009, ln_1010, ln_1011, ln_1012, ln_1013, ln_1014, ln_1015,
  ln_1016, ln_1017, ln_1018, ln_1019, ln_1020, ln_1021, ln_1022, ln_1023, ln_1024, ln_1025, ln_1026, ln_1027,
  ln_1028, ln_1029, ln_1030, ln_1031, ln_1032, ln_1033, ln_1034, ln_1035, ln_1036, ln_1037, ln_1038, ln_1039,
  ln_1040, ln_1041, ln_1042, ln_1043, ln_1044, ln_1045, ln_1046, ln_1047, ln_1048, ln_1049]

private def lnArr_7 : List LowerNode :=
  [ln_1050, ln_1051, ln_1052, ln_1053, ln_1054, ln_1055, ln_1056, ln_1057, ln_1058, ln_1059, ln_1060, ln_1061,
  ln_1062, ln_1063, ln_1064, ln_1065, ln_1066, ln_1067, ln_1068, ln_1069, ln_1070, ln_1071, ln_1072, ln_1073,
  ln_1074, ln_1075, ln_1076, ln_1077, ln_1078, ln_1079, ln_1080, ln_1081, ln_1082, ln_1083, ln_1084, ln_1085,
  ln_1086, ln_1087, ln_1088, ln_1089, ln_1090, ln_1091, ln_1092, ln_1093, ln_1094, ln_1095, ln_1096, ln_1097,
  ln_1098, ln_1099, ln_1100, ln_1101, ln_1102, ln_1103, ln_1104, ln_1105, ln_1106, ln_1107, ln_1108, ln_1109,
  ln_1110, ln_1111, ln_1112, ln_1113, ln_1114, ln_1115, ln_1116, ln_1117, ln_1118, ln_1119, ln_1120, ln_1121,
  ln_1122, ln_1123, ln_1124, ln_1125, ln_1126, ln_1127, ln_1128, ln_1129, ln_1130, ln_1131, ln_1132, ln_1133,
  ln_1134, ln_1135, ln_1136, ln_1137, ln_1138, ln_1139, ln_1140, ln_1141, ln_1142, ln_1143, ln_1144, ln_1145,
  ln_1146, ln_1147, ln_1148, ln_1149, ln_1150, ln_1151, ln_1152, ln_1153, ln_1154, ln_1155, ln_1156, ln_1157,
  ln_1158, ln_1159, ln_1160, ln_1161, ln_1162, ln_1163, ln_1164, ln_1165, ln_1166, ln_1167, ln_1168, ln_1169,
  ln_1170, ln_1171, ln_1172, ln_1173, ln_1174, ln_1175, ln_1176, ln_1177, ln_1178, ln_1179, ln_1180, ln_1181,
  ln_1182, ln_1183, ln_1184, ln_1185, ln_1186, ln_1187, ln_1188, ln_1189, ln_1190, ln_1191, ln_1192, ln_1193,
  ln_1194, ln_1195, ln_1196, ln_1197, ln_1198, ln_1199]

private def lnArr_8 : List LowerNode :=
  [ln_1200, ln_1201, ln_1202, ln_1203, ln_1204, ln_1205, ln_1206, ln_1207, ln_1208, ln_1209, ln_1210, ln_1211,
  ln_1212, ln_1213, ln_1214, ln_1215, ln_1216, ln_1217, ln_1218, ln_1219, ln_1220, ln_1221, ln_1222, ln_1223,
  ln_1224, ln_1225, ln_1226, ln_1227, ln_1228, ln_1229, ln_1230, ln_1231, ln_1232, ln_1233, ln_1234, ln_1235,
  ln_1236, ln_1237, ln_1238, ln_1239, ln_1240, ln_1241, ln_1242, ln_1243, ln_1244, ln_1245, ln_1246, ln_1247,
  ln_1248, ln_1249, ln_1250, ln_1251, ln_1252, ln_1253, ln_1254, ln_1255, ln_1256, ln_1257, ln_1258, ln_1259,
  ln_1260, ln_1261, ln_1262, ln_1263, ln_1264, ln_1265, ln_1266, ln_1267, ln_1268, ln_1269, ln_1270, ln_1271,
  ln_1272, ln_1273, ln_1274, ln_1275, ln_1276, ln_1277, ln_1278, ln_1279, ln_1280, ln_1281, ln_1282, ln_1283,
  ln_1284, ln_1285, ln_1286, ln_1287, ln_1288, ln_1289, ln_1290, ln_1291, ln_1292, ln_1293, ln_1294, ln_1295,
  ln_1296, ln_1297, ln_1298, ln_1299, ln_1300, ln_1301, ln_1302, ln_1303, ln_1304, ln_1305, ln_1306, ln_1307,
  ln_1308, ln_1309, ln_1310, ln_1311, ln_1312, ln_1313, ln_1314, ln_1315, ln_1316, ln_1317, ln_1318, ln_1319,
  ln_1320, ln_1321, ln_1322, ln_1323, ln_1324, ln_1325, ln_1326, ln_1327, ln_1328, ln_1329, ln_1330, ln_1331,
  ln_1332, ln_1333, ln_1334, ln_1335, ln_1336, ln_1337, ln_1338, ln_1339, ln_1340, ln_1341, ln_1342, ln_1343,
  ln_1344, ln_1345, ln_1346, ln_1347, ln_1348, ln_1349]

private def lnArr_9 : List LowerNode :=
  [ln_1350, ln_1351, ln_1352, ln_1353, ln_1354, ln_1355, ln_1356, ln_1357, ln_1358, ln_1359, ln_1360, ln_1361,
  ln_1362, ln_1363, ln_1364, ln_1365, ln_1366, ln_1367, ln_1368, ln_1369, ln_1370, ln_1371, ln_1372, ln_1373,
  ln_1374, ln_1375, ln_1376, ln_1377, ln_1378, ln_1379, ln_1380, ln_1381, ln_1382, ln_1383, ln_1384, ln_1385,
  ln_1386, ln_1387, ln_1388, ln_1389, ln_1390, ln_1391, ln_1392, ln_1393, ln_1394, ln_1395, ln_1396, ln_1397,
  ln_1398, ln_1399, ln_1400, ln_1401, ln_1402, ln_1403, ln_1404, ln_1405, ln_1406, ln_1407, ln_1408, ln_1409,
  ln_1410, ln_1411, ln_1412, ln_1413, ln_1414, ln_1415, ln_1416, ln_1417, ln_1418, ln_1419, ln_1420, ln_1421,
  ln_1422, ln_1423, ln_1424, ln_1425, ln_1426, ln_1427, ln_1428, ln_1429, ln_1430, ln_1431, ln_1432, ln_1433,
  ln_1434, ln_1435, ln_1436, ln_1437, ln_1438, ln_1439, ln_1440, ln_1441, ln_1442, ln_1443, ln_1444, ln_1445,
  ln_1446, ln_1447, ln_1448, ln_1449, ln_1450, ln_1451, ln_1452, ln_1453, ln_1454, ln_1455, ln_1456, ln_1457,
  ln_1458, ln_1459, ln_1460, ln_1461, ln_1462, ln_1463, ln_1464, ln_1465, ln_1466, ln_1467, ln_1468]

def lowerCertNodesList : List LowerNode :=
    lnArr_0 ++ lnArr_1 ++ lnArr_2 ++ lnArr_3 ++ lnArr_4 ++ lnArr_5 ++ lnArr_6 ++ lnArr_7 ++ lnArr_8 ++ lnArr_9

def lowerCert : LowerCert :=
  ⟨lowerCertNodesList.toArray, 0,
    #[⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 13⟩, ⟨`LeanSVM.Input.skipAccounts, "fn_0_", 8⟩,
    ⟨`Percolator.Matcher.handlePropAmmQuote, "fn_2_", 66⟩, ⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 76⟩,
    ⟨`LeanSVM.Input.skipAccounts, "fn_0_", 71⟩, ⟨`Percolator.Matcher.searchDiscount, "fn_3_", 441⟩,
    ⟨`Percolator.Matcher.searchDiscount, "fn_3_", 519⟩, ⟨`Percolator.Matcher.quoteBatchOffersLoop, "fn_4_",
    534⟩, ⟨`Percolator.Matcher.checkMarketAllowedLoop, "fn_5_", 614⟩, ⟨`LeanSVM.Math.mulDiv64, "fn_6_", 656⟩,
    ⟨Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.LeanSVM.Math 0) "LeanSVM") "Math")
      "mulDiv128Slow",
    "fn_7_", 670⟩, ⟨`LeanSVM.Math.mulDiv64, "fn_6_", 882⟩, ⟨`Percolator.Matcher.handleUpdatePropAmm, "fn_8_",
    928⟩, ⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 13⟩, ⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 13⟩,
    ⟨`LeanSVM.Input.skipAccounts, "fn_0_", 71⟩, ⟨`Percolator.Matcher.handleInitPropAmm, "fn_9_", 1152⟩,
    ⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 13⟩, ⟨`LeanSVM.AccountView.nextCursor, "fn_1_", 13⟩,
    ⟨`LeanSVM.Input.skipAccounts, "fn_0_", 71⟩, ⟨`LeanSVM.CPI.zeroWords, "fn_10_", 1326⟩,
    ⟨`Percolator.Matcher.copyAllowedMarketsLoop, "fn_11_", 1404⟩]⟩

end Percolator.Matchers.Proofs.CertBytes
