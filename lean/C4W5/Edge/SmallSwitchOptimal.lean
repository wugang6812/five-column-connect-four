import C4W5.Edge.SmallSwitchPart0
import C4W5.Edge.SmallSwitchPart1
import C4W5.Edge.SmallSwitchPart2
import C4W5.Edge.SmallSwitchPart3
import C4W5.Edge.SmallSwitchPart4
import C4W5.Edge.SmallSwitchPart5
import C4W5.Edge.SmallSwitchPart6
import C4W5.Edge.SmallSwitchPart7
import C4W5.Edge.SmallSwitchPart8
import C4W5.Edge.SmallSwitchPart9
import C4W5.Edge.SmallSwitchPart10
import C4W5.Edge.SmallSwitchPart11
import C4W5.Edge.SmallSwitchPart12
import C4W5.Edge.SmallSwitchPart13
import C4W5.Edge.SmallSwitchPart14
import C4W5.Edge.SmallSwitchPart15
import C4W5.Edge.CreditReceipt
import C4W5.Edge.Optimal
namespace Grand.SwitchSmall.Data
open C4W5.PackedBank Connect4.NarrowBoards C4W5 Grand.Kernel Grand.Switch Grand.Credit Grand.SwitchSmall
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem h2_b0_op0_insufficient : ¬ CanWithCredit 2 0 (play (emptyBoard 5) 0 .black) := by
  apply no_strategy_at (H := 2) (B := 0) (t := bank2) (by decide) bank2g0_ok 0
  decide +kernel
theorem bank4i0_ok : all (radixH 4) (rowH 4 bank4) bank4i0=true := all_branch bank4g0_ok bank4g1_ok
theorem bank4i1_ok : all (radixH 4) (rowH 4 bank4) bank4i1=true := all_branch bank4g2_ok bank4g3_ok
theorem bank4i2_ok : all (radixH 4) (rowH 4 bank4) bank4i2=true := all_branch bank4i0_ok bank4i1_ok
theorem bank4i3_ok : all (radixH 4) (rowH 4 bank4) bank4i3=true := all_branch bank4g4_ok bank4g5_ok
theorem bank4i4_ok : all (radixH 4) (rowH 4 bank4) bank4i4=true := all_branch bank4g7_ok bank4g8_ok
theorem bank4i5_ok : all (radixH 4) (rowH 4 bank4) bank4i5=true := all_branch bank4g6_ok bank4i4_ok
theorem bank4i6_ok : all (radixH 4) (rowH 4 bank4) bank4i6=true := all_branch bank4i3_ok bank4i5_ok
theorem bank4i7_ok : all (radixH 4) (rowH 4 bank4) bank4i7=true := all_branch bank4i2_ok bank4i6_ok
theorem h4_b1_insufficient (c : Fin 5) : ¬ CanWithCredit 4 1 (play (emptyBoard 5) c .black) := by
  apply no_strategy_at (H := 4) (B := 1) (t := bank4) (by decide) bank4i7_ok c
  fin_cases c <;> decide +kernel
theorem bank6i0_ok : all (radixH 6) (rowH 6 bank6) bank6i0=true := all_branch bank6g1_ok bank6g2_ok
theorem bank6i1_ok : all (radixH 6) (rowH 6 bank6) bank6i1=true := all_branch bank6g0_ok bank6i0_ok
theorem bank6i2_ok : all (radixH 6) (rowH 6 bank6) bank6i2=true := all_branch bank6g3_ok bank6g4_ok
theorem bank6i3_ok : all (radixH 6) (rowH 6 bank6) bank6i3=true := all_branch bank6g5_ok bank6g6_ok
theorem bank6i4_ok : all (radixH 6) (rowH 6 bank6) bank6i4=true := all_branch bank6i2_ok bank6i3_ok
theorem bank6i5_ok : all (radixH 6) (rowH 6 bank6) bank6i5=true := all_branch bank6i1_ok bank6i4_ok
theorem bank6i6_ok : all (radixH 6) (rowH 6 bank6) bank6i6=true := all_branch bank6g8_ok bank6g9_ok
theorem bank6i7_ok : all (radixH 6) (rowH 6 bank6) bank6i7=true := all_branch bank6g7_ok bank6i6_ok
theorem bank6i8_ok : all (radixH 6) (rowH 6 bank6) bank6i8=true := all_branch bank6g10_ok bank6g11_ok
theorem bank6i9_ok : all (radixH 6) (rowH 6 bank6) bank6i9=true := all_branch bank6g12_ok bank6g13_ok
theorem bank6i10_ok : all (radixH 6) (rowH 6 bank6) bank6i10=true := all_branch bank6i8_ok bank6i9_ok
theorem bank6i11_ok : all (radixH 6) (rowH 6 bank6) bank6i11=true := all_branch bank6i7_ok bank6i10_ok
theorem bank6i12_ok : all (radixH 6) (rowH 6 bank6) bank6i12=true := all_branch bank6i5_ok bank6i11_ok
theorem bank6i13_ok : all (radixH 6) (rowH 6 bank6) bank6i13=true := all_branch bank6g15_ok bank6g16_ok
theorem bank6i14_ok : all (radixH 6) (rowH 6 bank6) bank6i14=true := all_branch bank6g14_ok bank6i13_ok
theorem bank6i15_ok : all (radixH 6) (rowH 6 bank6) bank6i15=true := all_branch bank6g17_ok bank6g18_ok
theorem bank6i16_ok : all (radixH 6) (rowH 6 bank6) bank6i16=true := all_branch bank6g19_ok bank6g20_ok
theorem bank6i17_ok : all (radixH 6) (rowH 6 bank6) bank6i17=true := all_branch bank6i15_ok bank6i16_ok
theorem bank6i18_ok : all (radixH 6) (rowH 6 bank6) bank6i18=true := all_branch bank6i14_ok bank6i17_ok
theorem bank6i19_ok : all (radixH 6) (rowH 6 bank6) bank6i19=true := all_branch bank6g22_ok bank6g23_ok
theorem bank6i20_ok : all (radixH 6) (rowH 6 bank6) bank6i20=true := all_branch bank6g21_ok bank6i19_ok
theorem bank6i21_ok : all (radixH 6) (rowH 6 bank6) bank6i21=true := all_branch bank6g24_ok bank6g25_ok
theorem bank6i22_ok : all (radixH 6) (rowH 6 bank6) bank6i22=true := all_branch bank6g26_ok bank6g27_ok
theorem bank6i23_ok : all (radixH 6) (rowH 6 bank6) bank6i23=true := all_branch bank6i21_ok bank6i22_ok
theorem bank6i24_ok : all (radixH 6) (rowH 6 bank6) bank6i24=true := all_branch bank6i20_ok bank6i23_ok
theorem bank6i25_ok : all (radixH 6) (rowH 6 bank6) bank6i25=true := all_branch bank6i18_ok bank6i24_ok
theorem bank6i26_ok : all (radixH 6) (rowH 6 bank6) bank6i26=true := all_branch bank6i12_ok bank6i25_ok
theorem bank6i27_ok : all (radixH 6) (rowH 6 bank6) bank6i27=true := all_branch bank6g29_ok bank6g30_ok
theorem bank6i28_ok : all (radixH 6) (rowH 6 bank6) bank6i28=true := all_branch bank6g28_ok bank6i27_ok
theorem bank6i29_ok : all (radixH 6) (rowH 6 bank6) bank6i29=true := all_branch bank6g31_ok bank6g32_ok
theorem bank6i30_ok : all (radixH 6) (rowH 6 bank6) bank6i30=true := all_branch bank6g33_ok bank6g34_ok
theorem bank6i31_ok : all (radixH 6) (rowH 6 bank6) bank6i31=true := all_branch bank6i29_ok bank6i30_ok
theorem bank6i32_ok : all (radixH 6) (rowH 6 bank6) bank6i32=true := all_branch bank6i28_ok bank6i31_ok
theorem bank6i33_ok : all (radixH 6) (rowH 6 bank6) bank6i33=true := all_branch bank6g36_ok bank6g37_ok
theorem bank6i34_ok : all (radixH 6) (rowH 6 bank6) bank6i34=true := all_branch bank6g35_ok bank6i33_ok
theorem bank6i35_ok : all (radixH 6) (rowH 6 bank6) bank6i35=true := all_branch bank6g38_ok bank6g39_ok
theorem bank6i36_ok : all (radixH 6) (rowH 6 bank6) bank6i36=true := all_branch bank6g40_ok bank6g41_ok
theorem bank6i37_ok : all (radixH 6) (rowH 6 bank6) bank6i37=true := all_branch bank6i35_ok bank6i36_ok
theorem bank6i38_ok : all (radixH 6) (rowH 6 bank6) bank6i38=true := all_branch bank6i34_ok bank6i37_ok
theorem bank6i39_ok : all (radixH 6) (rowH 6 bank6) bank6i39=true := all_branch bank6i32_ok bank6i38_ok
theorem bank6i40_ok : all (radixH 6) (rowH 6 bank6) bank6i40=true := all_branch bank6g43_ok bank6g44_ok
theorem bank6i41_ok : all (radixH 6) (rowH 6 bank6) bank6i41=true := all_branch bank6g42_ok bank6i40_ok
theorem bank6i42_ok : all (radixH 6) (rowH 6 bank6) bank6i42=true := all_branch bank6g45_ok bank6g46_ok
theorem bank6i43_ok : all (radixH 6) (rowH 6 bank6) bank6i43=true := all_branch bank6g47_ok bank6g48_ok
theorem bank6i44_ok : all (radixH 6) (rowH 6 bank6) bank6i44=true := all_branch bank6i42_ok bank6i43_ok
theorem bank6i45_ok : all (radixH 6) (rowH 6 bank6) bank6i45=true := all_branch bank6i41_ok bank6i44_ok
theorem bank6i46_ok : all (radixH 6) (rowH 6 bank6) bank6i46=true := all_branch bank6g49_ok bank6g50_ok
theorem bank6i47_ok : all (radixH 6) (rowH 6 bank6) bank6i47=true := all_branch bank6g51_ok bank6g52_ok
theorem bank6i48_ok : all (radixH 6) (rowH 6 bank6) bank6i48=true := all_branch bank6i46_ok bank6i47_ok
theorem bank6i49_ok : all (radixH 6) (rowH 6 bank6) bank6i49=true := all_branch bank6g53_ok bank6g54_ok
theorem bank6i50_ok : all (radixH 6) (rowH 6 bank6) bank6i50=true := all_branch bank6g55_ok bank6g56_ok
theorem bank6i51_ok : all (radixH 6) (rowH 6 bank6) bank6i51=true := all_branch bank6i49_ok bank6i50_ok
theorem bank6i52_ok : all (radixH 6) (rowH 6 bank6) bank6i52=true := all_branch bank6i48_ok bank6i51_ok
theorem bank6i53_ok : all (radixH 6) (rowH 6 bank6) bank6i53=true := all_branch bank6i45_ok bank6i52_ok
theorem bank6i54_ok : all (radixH 6) (rowH 6 bank6) bank6i54=true := all_branch bank6i39_ok bank6i53_ok
theorem bank6i55_ok : all (radixH 6) (rowH 6 bank6) bank6i55=true := all_branch bank6i26_ok bank6i54_ok
theorem bank6i56_ok : all (radixH 6) (rowH 6 bank6) bank6i56=true := all_branch bank6g58_ok bank6g59_ok
theorem bank6i57_ok : all (radixH 6) (rowH 6 bank6) bank6i57=true := all_branch bank6g57_ok bank6i56_ok
theorem bank6i58_ok : all (radixH 6) (rowH 6 bank6) bank6i58=true := all_branch bank6g60_ok bank6g61_ok
theorem bank6i59_ok : all (radixH 6) (rowH 6 bank6) bank6i59=true := all_branch bank6g62_ok bank6g63_ok
theorem bank6i60_ok : all (radixH 6) (rowH 6 bank6) bank6i60=true := all_branch bank6i58_ok bank6i59_ok
theorem bank6i61_ok : all (radixH 6) (rowH 6 bank6) bank6i61=true := all_branch bank6i57_ok bank6i60_ok
theorem bank6i62_ok : all (radixH 6) (rowH 6 bank6) bank6i62=true := all_branch bank6g65_ok bank6g66_ok
theorem bank6i63_ok : all (radixH 6) (rowH 6 bank6) bank6i63=true := all_branch bank6g64_ok bank6i62_ok
theorem bank6i64_ok : all (radixH 6) (rowH 6 bank6) bank6i64=true := all_branch bank6g67_ok bank6g68_ok
theorem bank6i65_ok : all (radixH 6) (rowH 6 bank6) bank6i65=true := all_branch bank6g69_ok bank6g70_ok
theorem bank6i66_ok : all (radixH 6) (rowH 6 bank6) bank6i66=true := all_branch bank6i64_ok bank6i65_ok
theorem bank6i67_ok : all (radixH 6) (rowH 6 bank6) bank6i67=true := all_branch bank6i63_ok bank6i66_ok
theorem bank6i68_ok : all (radixH 6) (rowH 6 bank6) bank6i68=true := all_branch bank6i61_ok bank6i67_ok
theorem bank6i69_ok : all (radixH 6) (rowH 6 bank6) bank6i69=true := all_branch bank6g72_ok bank6g73_ok
theorem bank6i70_ok : all (radixH 6) (rowH 6 bank6) bank6i70=true := all_branch bank6g71_ok bank6i69_ok
theorem bank6i71_ok : all (radixH 6) (rowH 6 bank6) bank6i71=true := all_branch bank6g74_ok bank6g75_ok
theorem bank6i72_ok : all (radixH 6) (rowH 6 bank6) bank6i72=true := all_branch bank6g76_ok bank6g77_ok
theorem bank6i73_ok : all (radixH 6) (rowH 6 bank6) bank6i73=true := all_branch bank6i71_ok bank6i72_ok
theorem bank6i74_ok : all (radixH 6) (rowH 6 bank6) bank6i74=true := all_branch bank6i70_ok bank6i73_ok
theorem bank6i75_ok : all (radixH 6) (rowH 6 bank6) bank6i75=true := all_branch bank6g79_ok bank6g80_ok
theorem bank6i76_ok : all (radixH 6) (rowH 6 bank6) bank6i76=true := all_branch bank6g78_ok bank6i75_ok
theorem bank6i77_ok : all (radixH 6) (rowH 6 bank6) bank6i77=true := all_branch bank6g81_ok bank6g82_ok
theorem bank6i78_ok : all (radixH 6) (rowH 6 bank6) bank6i78=true := all_branch bank6g83_ok bank6g84_ok
theorem bank6i79_ok : all (radixH 6) (rowH 6 bank6) bank6i79=true := all_branch bank6i77_ok bank6i78_ok
theorem bank6i80_ok : all (radixH 6) (rowH 6 bank6) bank6i80=true := all_branch bank6i76_ok bank6i79_ok
theorem bank6i81_ok : all (radixH 6) (rowH 6 bank6) bank6i81=true := all_branch bank6i74_ok bank6i80_ok
theorem bank6i82_ok : all (radixH 6) (rowH 6 bank6) bank6i82=true := all_branch bank6i68_ok bank6i81_ok
theorem bank6i83_ok : all (radixH 6) (rowH 6 bank6) bank6i83=true := all_branch bank6g86_ok bank6g87_ok
theorem bank6i84_ok : all (radixH 6) (rowH 6 bank6) bank6i84=true := all_branch bank6g85_ok bank6i83_ok
theorem bank6i85_ok : all (radixH 6) (rowH 6 bank6) bank6i85=true := all_branch bank6g88_ok bank6g89_ok
theorem bank6i86_ok : all (radixH 6) (rowH 6 bank6) bank6i86=true := all_branch bank6g90_ok bank6g91_ok
theorem bank6i87_ok : all (radixH 6) (rowH 6 bank6) bank6i87=true := all_branch bank6i85_ok bank6i86_ok
theorem bank6i88_ok : all (radixH 6) (rowH 6 bank6) bank6i88=true := all_branch bank6i84_ok bank6i87_ok
theorem bank6i89_ok : all (radixH 6) (rowH 6 bank6) bank6i89=true := all_branch bank6g93_ok bank6g94_ok
theorem bank6i90_ok : all (radixH 6) (rowH 6 bank6) bank6i90=true := all_branch bank6g92_ok bank6i89_ok
theorem bank6i91_ok : all (radixH 6) (rowH 6 bank6) bank6i91=true := all_branch bank6g95_ok bank6g96_ok
theorem bank6i92_ok : all (radixH 6) (rowH 6 bank6) bank6i92=true := all_branch bank6g97_ok bank6g98_ok
theorem bank6i93_ok : all (radixH 6) (rowH 6 bank6) bank6i93=true := all_branch bank6i91_ok bank6i92_ok
theorem bank6i94_ok : all (radixH 6) (rowH 6 bank6) bank6i94=true := all_branch bank6i90_ok bank6i93_ok
theorem bank6i95_ok : all (radixH 6) (rowH 6 bank6) bank6i95=true := all_branch bank6i88_ok bank6i94_ok
theorem bank6i96_ok : all (radixH 6) (rowH 6 bank6) bank6i96=true := all_branch bank6g100_ok bank6g101_ok
theorem bank6i97_ok : all (radixH 6) (rowH 6 bank6) bank6i97=true := all_branch bank6g99_ok bank6i96_ok
theorem bank6i98_ok : all (radixH 6) (rowH 6 bank6) bank6i98=true := all_branch bank6g102_ok bank6g103_ok
theorem bank6i99_ok : all (radixH 6) (rowH 6 bank6) bank6i99=true := all_branch bank6g104_ok bank6g105_ok
theorem bank6i100_ok : all (radixH 6) (rowH 6 bank6) bank6i100=true := all_branch bank6i98_ok bank6i99_ok
theorem bank6i101_ok : all (radixH 6) (rowH 6 bank6) bank6i101=true := all_branch bank6i97_ok bank6i100_ok
theorem bank6i102_ok : all (radixH 6) (rowH 6 bank6) bank6i102=true := all_branch bank6g106_ok bank6g107_ok
theorem bank6i103_ok : all (radixH 6) (rowH 6 bank6) bank6i103=true := all_branch bank6g108_ok bank6g109_ok
theorem bank6i104_ok : all (radixH 6) (rowH 6 bank6) bank6i104=true := all_branch bank6i102_ok bank6i103_ok
theorem bank6i105_ok : all (radixH 6) (rowH 6 bank6) bank6i105=true := all_branch bank6g110_ok bank6g111_ok
theorem bank6i106_ok : all (radixH 6) (rowH 6 bank6) bank6i106=true := all_branch bank6g112_ok bank6g113_ok
theorem bank6i107_ok : all (radixH 6) (rowH 6 bank6) bank6i107=true := all_branch bank6i105_ok bank6i106_ok
theorem bank6i108_ok : all (radixH 6) (rowH 6 bank6) bank6i108=true := all_branch bank6i104_ok bank6i107_ok
theorem bank6i109_ok : all (radixH 6) (rowH 6 bank6) bank6i109=true := all_branch bank6i101_ok bank6i108_ok
theorem bank6i110_ok : all (radixH 6) (rowH 6 bank6) bank6i110=true := all_branch bank6i95_ok bank6i109_ok
theorem bank6i111_ok : all (radixH 6) (rowH 6 bank6) bank6i111=true := all_branch bank6i82_ok bank6i110_ok
theorem bank6i112_ok : all (radixH 6) (rowH 6 bank6) bank6i112=true := all_branch bank6i55_ok bank6i111_ok
theorem bank6i113_ok : all (radixH 6) (rowH 6 bank6) bank6i113=true := all_branch bank6g115_ok bank6g116_ok
theorem bank6i114_ok : all (radixH 6) (rowH 6 bank6) bank6i114=true := all_branch bank6g114_ok bank6i113_ok
theorem bank6i115_ok : all (radixH 6) (rowH 6 bank6) bank6i115=true := all_branch bank6g117_ok bank6g118_ok
theorem bank6i116_ok : all (radixH 6) (rowH 6 bank6) bank6i116=true := all_branch bank6g119_ok bank6g120_ok
theorem bank6i117_ok : all (radixH 6) (rowH 6 bank6) bank6i117=true := all_branch bank6i115_ok bank6i116_ok
theorem bank6i118_ok : all (radixH 6) (rowH 6 bank6) bank6i118=true := all_branch bank6i114_ok bank6i117_ok
theorem bank6i119_ok : all (radixH 6) (rowH 6 bank6) bank6i119=true := all_branch bank6g122_ok bank6g123_ok
theorem bank6i120_ok : all (radixH 6) (rowH 6 bank6) bank6i120=true := all_branch bank6g121_ok bank6i119_ok
theorem bank6i121_ok : all (radixH 6) (rowH 6 bank6) bank6i121=true := all_branch bank6g124_ok bank6g125_ok
theorem bank6i122_ok : all (radixH 6) (rowH 6 bank6) bank6i122=true := all_branch bank6g126_ok bank6g127_ok
theorem bank6i123_ok : all (radixH 6) (rowH 6 bank6) bank6i123=true := all_branch bank6i121_ok bank6i122_ok
theorem bank6i124_ok : all (radixH 6) (rowH 6 bank6) bank6i124=true := all_branch bank6i120_ok bank6i123_ok
theorem bank6i125_ok : all (radixH 6) (rowH 6 bank6) bank6i125=true := all_branch bank6i118_ok bank6i124_ok
theorem bank6i126_ok : all (radixH 6) (rowH 6 bank6) bank6i126=true := all_branch bank6g129_ok bank6g130_ok
theorem bank6i127_ok : all (radixH 6) (rowH 6 bank6) bank6i127=true := all_branch bank6g128_ok bank6i126_ok
theorem bank6i128_ok : all (radixH 6) (rowH 6 bank6) bank6i128=true := all_branch bank6g131_ok bank6g132_ok
theorem bank6i129_ok : all (radixH 6) (rowH 6 bank6) bank6i129=true := all_branch bank6g133_ok bank6g134_ok
theorem bank6i130_ok : all (radixH 6) (rowH 6 bank6) bank6i130=true := all_branch bank6i128_ok bank6i129_ok
theorem bank6i131_ok : all (radixH 6) (rowH 6 bank6) bank6i131=true := all_branch bank6i127_ok bank6i130_ok
theorem bank6i132_ok : all (radixH 6) (rowH 6 bank6) bank6i132=true := all_branch bank6g136_ok bank6g137_ok
theorem bank6i133_ok : all (radixH 6) (rowH 6 bank6) bank6i133=true := all_branch bank6g135_ok bank6i132_ok
theorem bank6i134_ok : all (radixH 6) (rowH 6 bank6) bank6i134=true := all_branch bank6g138_ok bank6g139_ok
theorem bank6i135_ok : all (radixH 6) (rowH 6 bank6) bank6i135=true := all_branch bank6g140_ok bank6g141_ok
theorem bank6i136_ok : all (radixH 6) (rowH 6 bank6) bank6i136=true := all_branch bank6i134_ok bank6i135_ok
theorem bank6i137_ok : all (radixH 6) (rowH 6 bank6) bank6i137=true := all_branch bank6i133_ok bank6i136_ok
theorem bank6i138_ok : all (radixH 6) (rowH 6 bank6) bank6i138=true := all_branch bank6i131_ok bank6i137_ok
theorem bank6i139_ok : all (radixH 6) (rowH 6 bank6) bank6i139=true := all_branch bank6i125_ok bank6i138_ok
theorem bank6i140_ok : all (radixH 6) (rowH 6 bank6) bank6i140=true := all_branch bank6g143_ok bank6g144_ok
theorem bank6i141_ok : all (radixH 6) (rowH 6 bank6) bank6i141=true := all_branch bank6g142_ok bank6i140_ok
theorem bank6i142_ok : all (radixH 6) (rowH 6 bank6) bank6i142=true := all_branch bank6g145_ok bank6g146_ok
theorem bank6i143_ok : all (radixH 6) (rowH 6 bank6) bank6i143=true := all_branch bank6g147_ok bank6g148_ok
theorem bank6i144_ok : all (radixH 6) (rowH 6 bank6) bank6i144=true := all_branch bank6i142_ok bank6i143_ok
theorem bank6i145_ok : all (radixH 6) (rowH 6 bank6) bank6i145=true := all_branch bank6i141_ok bank6i144_ok
theorem bank6i146_ok : all (radixH 6) (rowH 6 bank6) bank6i146=true := all_branch bank6g150_ok bank6g151_ok
theorem bank6i147_ok : all (radixH 6) (rowH 6 bank6) bank6i147=true := all_branch bank6g149_ok bank6i146_ok
theorem bank6i148_ok : all (radixH 6) (rowH 6 bank6) bank6i148=true := all_branch bank6g152_ok bank6g153_ok
theorem bank6i149_ok : all (radixH 6) (rowH 6 bank6) bank6i149=true := all_branch bank6g154_ok bank6g155_ok
theorem bank6i150_ok : all (radixH 6) (rowH 6 bank6) bank6i150=true := all_branch bank6i148_ok bank6i149_ok
theorem bank6i151_ok : all (radixH 6) (rowH 6 bank6) bank6i151=true := all_branch bank6i147_ok bank6i150_ok
theorem bank6i152_ok : all (radixH 6) (rowH 6 bank6) bank6i152=true := all_branch bank6i145_ok bank6i151_ok
theorem bank6i153_ok : all (radixH 6) (rowH 6 bank6) bank6i153=true := all_branch bank6g157_ok bank6g158_ok
theorem bank6i154_ok : all (radixH 6) (rowH 6 bank6) bank6i154=true := all_branch bank6g156_ok bank6i153_ok
theorem bank6i155_ok : all (radixH 6) (rowH 6 bank6) bank6i155=true := all_branch bank6g159_ok bank6g160_ok
theorem bank6i156_ok : all (radixH 6) (rowH 6 bank6) bank6i156=true := all_branch bank6g161_ok bank6g162_ok
theorem bank6i157_ok : all (radixH 6) (rowH 6 bank6) bank6i157=true := all_branch bank6i155_ok bank6i156_ok
theorem bank6i158_ok : all (radixH 6) (rowH 6 bank6) bank6i158=true := all_branch bank6i154_ok bank6i157_ok
theorem bank6i159_ok : all (radixH 6) (rowH 6 bank6) bank6i159=true := all_branch bank6g163_ok bank6g164_ok
theorem bank6i160_ok : all (radixH 6) (rowH 6 bank6) bank6i160=true := all_branch bank6g165_ok bank6g166_ok
theorem bank6i161_ok : all (radixH 6) (rowH 6 bank6) bank6i161=true := all_branch bank6i159_ok bank6i160_ok
theorem bank6i162_ok : all (radixH 6) (rowH 6 bank6) bank6i162=true := all_branch bank6g167_ok bank6g168_ok
theorem bank6i163_ok : all (radixH 6) (rowH 6 bank6) bank6i163=true := all_branch bank6g169_ok bank6g170_ok
theorem bank6i164_ok : all (radixH 6) (rowH 6 bank6) bank6i164=true := all_branch bank6i162_ok bank6i163_ok
theorem bank6i165_ok : all (radixH 6) (rowH 6 bank6) bank6i165=true := all_branch bank6i161_ok bank6i164_ok
theorem bank6i166_ok : all (radixH 6) (rowH 6 bank6) bank6i166=true := all_branch bank6i158_ok bank6i165_ok
theorem bank6i167_ok : all (radixH 6) (rowH 6 bank6) bank6i167=true := all_branch bank6i152_ok bank6i166_ok
theorem bank6i168_ok : all (radixH 6) (rowH 6 bank6) bank6i168=true := all_branch bank6i139_ok bank6i167_ok
theorem bank6i169_ok : all (radixH 6) (rowH 6 bank6) bank6i169=true := all_branch bank6g172_ok bank6g173_ok
theorem bank6i170_ok : all (radixH 6) (rowH 6 bank6) bank6i170=true := all_branch bank6g171_ok bank6i169_ok
theorem bank6i171_ok : all (radixH 6) (rowH 6 bank6) bank6i171=true := all_branch bank6g174_ok bank6g175_ok
theorem bank6i172_ok : all (radixH 6) (rowH 6 bank6) bank6i172=true := all_branch bank6g176_ok bank6g177_ok
theorem bank6i173_ok : all (radixH 6) (rowH 6 bank6) bank6i173=true := all_branch bank6i171_ok bank6i172_ok
theorem bank6i174_ok : all (radixH 6) (rowH 6 bank6) bank6i174=true := all_branch bank6i170_ok bank6i173_ok
theorem bank6i175_ok : all (radixH 6) (rowH 6 bank6) bank6i175=true := all_branch bank6g179_ok bank6g180_ok
theorem bank6i176_ok : all (radixH 6) (rowH 6 bank6) bank6i176=true := all_branch bank6g178_ok bank6i175_ok
theorem bank6i177_ok : all (radixH 6) (rowH 6 bank6) bank6i177=true := all_branch bank6g181_ok bank6g182_ok
theorem bank6i178_ok : all (radixH 6) (rowH 6 bank6) bank6i178=true := all_branch bank6g183_ok bank6g184_ok
theorem bank6i179_ok : all (radixH 6) (rowH 6 bank6) bank6i179=true := all_branch bank6i177_ok bank6i178_ok
theorem bank6i180_ok : all (radixH 6) (rowH 6 bank6) bank6i180=true := all_branch bank6i176_ok bank6i179_ok
theorem bank6i181_ok : all (radixH 6) (rowH 6 bank6) bank6i181=true := all_branch bank6i174_ok bank6i180_ok
theorem bank6i182_ok : all (radixH 6) (rowH 6 bank6) bank6i182=true := all_branch bank6g186_ok bank6g187_ok
theorem bank6i183_ok : all (radixH 6) (rowH 6 bank6) bank6i183=true := all_branch bank6g185_ok bank6i182_ok
theorem bank6i184_ok : all (radixH 6) (rowH 6 bank6) bank6i184=true := all_branch bank6g188_ok bank6g189_ok
theorem bank6i185_ok : all (radixH 6) (rowH 6 bank6) bank6i185=true := all_branch bank6g190_ok bank6g191_ok
theorem bank6i186_ok : all (radixH 6) (rowH 6 bank6) bank6i186=true := all_branch bank6i184_ok bank6i185_ok
theorem bank6i187_ok : all (radixH 6) (rowH 6 bank6) bank6i187=true := all_branch bank6i183_ok bank6i186_ok
theorem bank6i188_ok : all (radixH 6) (rowH 6 bank6) bank6i188=true := all_branch bank6g193_ok bank6g194_ok
theorem bank6i189_ok : all (radixH 6) (rowH 6 bank6) bank6i189=true := all_branch bank6g192_ok bank6i188_ok
theorem bank6i190_ok : all (radixH 6) (rowH 6 bank6) bank6i190=true := all_branch bank6g195_ok bank6g196_ok
theorem bank6i191_ok : all (radixH 6) (rowH 6 bank6) bank6i191=true := all_branch bank6g197_ok bank6g198_ok
theorem bank6i192_ok : all (radixH 6) (rowH 6 bank6) bank6i192=true := all_branch bank6i190_ok bank6i191_ok
theorem bank6i193_ok : all (radixH 6) (rowH 6 bank6) bank6i193=true := all_branch bank6i189_ok bank6i192_ok
theorem bank6i194_ok : all (radixH 6) (rowH 6 bank6) bank6i194=true := all_branch bank6i187_ok bank6i193_ok
theorem bank6i195_ok : all (radixH 6) (rowH 6 bank6) bank6i195=true := all_branch bank6i181_ok bank6i194_ok
theorem bank6i196_ok : all (radixH 6) (rowH 6 bank6) bank6i196=true := all_branch bank6g200_ok bank6g201_ok
theorem bank6i197_ok : all (radixH 6) (rowH 6 bank6) bank6i197=true := all_branch bank6g199_ok bank6i196_ok
theorem bank6i198_ok : all (radixH 6) (rowH 6 bank6) bank6i198=true := all_branch bank6g202_ok bank6g203_ok
theorem bank6i199_ok : all (radixH 6) (rowH 6 bank6) bank6i199=true := all_branch bank6g204_ok bank6g205_ok
theorem bank6i200_ok : all (radixH 6) (rowH 6 bank6) bank6i200=true := all_branch bank6i198_ok bank6i199_ok
theorem bank6i201_ok : all (radixH 6) (rowH 6 bank6) bank6i201=true := all_branch bank6i197_ok bank6i200_ok
theorem bank6i202_ok : all (radixH 6) (rowH 6 bank6) bank6i202=true := all_branch bank6g207_ok bank6g208_ok
theorem bank6i203_ok : all (radixH 6) (rowH 6 bank6) bank6i203=true := all_branch bank6g206_ok bank6i202_ok
theorem bank6i204_ok : all (radixH 6) (rowH 6 bank6) bank6i204=true := all_branch bank6g209_ok bank6g210_ok
theorem bank6i205_ok : all (radixH 6) (rowH 6 bank6) bank6i205=true := all_branch bank6g211_ok bank6g212_ok
theorem bank6i206_ok : all (radixH 6) (rowH 6 bank6) bank6i206=true := all_branch bank6i204_ok bank6i205_ok
theorem bank6i207_ok : all (radixH 6) (rowH 6 bank6) bank6i207=true := all_branch bank6i203_ok bank6i206_ok
theorem bank6i208_ok : all (radixH 6) (rowH 6 bank6) bank6i208=true := all_branch bank6i201_ok bank6i207_ok
theorem bank6i209_ok : all (radixH 6) (rowH 6 bank6) bank6i209=true := all_branch bank6g214_ok bank6g215_ok
theorem bank6i210_ok : all (radixH 6) (rowH 6 bank6) bank6i210=true := all_branch bank6g213_ok bank6i209_ok
theorem bank6i211_ok : all (radixH 6) (rowH 6 bank6) bank6i211=true := all_branch bank6g216_ok bank6g217_ok
theorem bank6i212_ok : all (radixH 6) (rowH 6 bank6) bank6i212=true := all_branch bank6g218_ok bank6g219_ok
theorem bank6i213_ok : all (radixH 6) (rowH 6 bank6) bank6i213=true := all_branch bank6i211_ok bank6i212_ok
theorem bank6i214_ok : all (radixH 6) (rowH 6 bank6) bank6i214=true := all_branch bank6i210_ok bank6i213_ok
theorem bank6i215_ok : all (radixH 6) (rowH 6 bank6) bank6i215=true := all_branch bank6g220_ok bank6g221_ok
theorem bank6i216_ok : all (radixH 6) (rowH 6 bank6) bank6i216=true := all_branch bank6g222_ok bank6g223_ok
theorem bank6i217_ok : all (radixH 6) (rowH 6 bank6) bank6i217=true := all_branch bank6i215_ok bank6i216_ok
theorem bank6i218_ok : all (radixH 6) (rowH 6 bank6) bank6i218=true := all_branch bank6g224_ok bank6g225_ok
theorem bank6i219_ok : all (radixH 6) (rowH 6 bank6) bank6i219=true := all_branch bank6g226_ok bank6g227_ok
theorem bank6i220_ok : all (radixH 6) (rowH 6 bank6) bank6i220=true := all_branch bank6i218_ok bank6i219_ok
theorem bank6i221_ok : all (radixH 6) (rowH 6 bank6) bank6i221=true := all_branch bank6i217_ok bank6i220_ok
theorem bank6i222_ok : all (radixH 6) (rowH 6 bank6) bank6i222=true := all_branch bank6i214_ok bank6i221_ok
theorem bank6i223_ok : all (radixH 6) (rowH 6 bank6) bank6i223=true := all_branch bank6i208_ok bank6i222_ok
theorem bank6i224_ok : all (radixH 6) (rowH 6 bank6) bank6i224=true := all_branch bank6i195_ok bank6i223_ok
theorem bank6i225_ok : all (radixH 6) (rowH 6 bank6) bank6i225=true := all_branch bank6i168_ok bank6i224_ok
theorem bank6i226_ok : all (radixH 6) (rowH 6 bank6) bank6i226=true := all_branch bank6i112_ok bank6i225_ok
theorem bank6i227_ok : all (radixH 6) (rowH 6 bank6) bank6i227=true := all_branch bank6g229_ok bank6g230_ok
theorem bank6i228_ok : all (radixH 6) (rowH 6 bank6) bank6i228=true := all_branch bank6g228_ok bank6i227_ok
theorem bank6i229_ok : all (radixH 6) (rowH 6 bank6) bank6i229=true := all_branch bank6g231_ok bank6g232_ok
theorem bank6i230_ok : all (radixH 6) (rowH 6 bank6) bank6i230=true := all_branch bank6g233_ok bank6g234_ok
theorem bank6i231_ok : all (radixH 6) (rowH 6 bank6) bank6i231=true := all_branch bank6i229_ok bank6i230_ok
theorem bank6i232_ok : all (radixH 6) (rowH 6 bank6) bank6i232=true := all_branch bank6i228_ok bank6i231_ok
theorem bank6i233_ok : all (radixH 6) (rowH 6 bank6) bank6i233=true := all_branch bank6g236_ok bank6g237_ok
theorem bank6i234_ok : all (radixH 6) (rowH 6 bank6) bank6i234=true := all_branch bank6g235_ok bank6i233_ok
theorem bank6i235_ok : all (radixH 6) (rowH 6 bank6) bank6i235=true := all_branch bank6g238_ok bank6g239_ok
theorem bank6i236_ok : all (radixH 6) (rowH 6 bank6) bank6i236=true := all_branch bank6g240_ok bank6g241_ok
theorem bank6i237_ok : all (radixH 6) (rowH 6 bank6) bank6i237=true := all_branch bank6i235_ok bank6i236_ok
theorem bank6i238_ok : all (radixH 6) (rowH 6 bank6) bank6i238=true := all_branch bank6i234_ok bank6i237_ok
theorem bank6i239_ok : all (radixH 6) (rowH 6 bank6) bank6i239=true := all_branch bank6i232_ok bank6i238_ok
theorem bank6i240_ok : all (radixH 6) (rowH 6 bank6) bank6i240=true := all_branch bank6g243_ok bank6g244_ok
theorem bank6i241_ok : all (radixH 6) (rowH 6 bank6) bank6i241=true := all_branch bank6g242_ok bank6i240_ok
theorem bank6i242_ok : all (radixH 6) (rowH 6 bank6) bank6i242=true := all_branch bank6g245_ok bank6g246_ok
theorem bank6i243_ok : all (radixH 6) (rowH 6 bank6) bank6i243=true := all_branch bank6g247_ok bank6g248_ok
theorem bank6i244_ok : all (radixH 6) (rowH 6 bank6) bank6i244=true := all_branch bank6i242_ok bank6i243_ok
theorem bank6i245_ok : all (radixH 6) (rowH 6 bank6) bank6i245=true := all_branch bank6i241_ok bank6i244_ok
theorem bank6i246_ok : all (radixH 6) (rowH 6 bank6) bank6i246=true := all_branch bank6g250_ok bank6g251_ok
theorem bank6i247_ok : all (radixH 6) (rowH 6 bank6) bank6i247=true := all_branch bank6g249_ok bank6i246_ok
theorem bank6i248_ok : all (radixH 6) (rowH 6 bank6) bank6i248=true := all_branch bank6g252_ok bank6g253_ok
theorem bank6i249_ok : all (radixH 6) (rowH 6 bank6) bank6i249=true := all_branch bank6g254_ok bank6g255_ok
theorem bank6i250_ok : all (radixH 6) (rowH 6 bank6) bank6i250=true := all_branch bank6i248_ok bank6i249_ok
theorem bank6i251_ok : all (radixH 6) (rowH 6 bank6) bank6i251=true := all_branch bank6i247_ok bank6i250_ok
theorem bank6i252_ok : all (radixH 6) (rowH 6 bank6) bank6i252=true := all_branch bank6i245_ok bank6i251_ok
theorem bank6i253_ok : all (radixH 6) (rowH 6 bank6) bank6i253=true := all_branch bank6i239_ok bank6i252_ok
theorem bank6i254_ok : all (radixH 6) (rowH 6 bank6) bank6i254=true := all_branch bank6g257_ok bank6g258_ok
theorem bank6i255_ok : all (radixH 6) (rowH 6 bank6) bank6i255=true := all_branch bank6g256_ok bank6i254_ok
theorem bank6i256_ok : all (radixH 6) (rowH 6 bank6) bank6i256=true := all_branch bank6g259_ok bank6g260_ok
theorem bank6i257_ok : all (radixH 6) (rowH 6 bank6) bank6i257=true := all_branch bank6g261_ok bank6g262_ok
theorem bank6i258_ok : all (radixH 6) (rowH 6 bank6) bank6i258=true := all_branch bank6i256_ok bank6i257_ok
theorem bank6i259_ok : all (radixH 6) (rowH 6 bank6) bank6i259=true := all_branch bank6i255_ok bank6i258_ok
theorem bank6i260_ok : all (radixH 6) (rowH 6 bank6) bank6i260=true := all_branch bank6g264_ok bank6g265_ok
theorem bank6i261_ok : all (radixH 6) (rowH 6 bank6) bank6i261=true := all_branch bank6g263_ok bank6i260_ok
theorem bank6i262_ok : all (radixH 6) (rowH 6 bank6) bank6i262=true := all_branch bank6g266_ok bank6g267_ok
theorem bank6i263_ok : all (radixH 6) (rowH 6 bank6) bank6i263=true := all_branch bank6g268_ok bank6g269_ok
theorem bank6i264_ok : all (radixH 6) (rowH 6 bank6) bank6i264=true := all_branch bank6i262_ok bank6i263_ok
theorem bank6i265_ok : all (radixH 6) (rowH 6 bank6) bank6i265=true := all_branch bank6i261_ok bank6i264_ok
theorem bank6i266_ok : all (radixH 6) (rowH 6 bank6) bank6i266=true := all_branch bank6i259_ok bank6i265_ok
theorem bank6i267_ok : all (radixH 6) (rowH 6 bank6) bank6i267=true := all_branch bank6g271_ok bank6g272_ok
theorem bank6i268_ok : all (radixH 6) (rowH 6 bank6) bank6i268=true := all_branch bank6g270_ok bank6i267_ok
theorem bank6i269_ok : all (radixH 6) (rowH 6 bank6) bank6i269=true := all_branch bank6g273_ok bank6g274_ok
theorem bank6i270_ok : all (radixH 6) (rowH 6 bank6) bank6i270=true := all_branch bank6g275_ok bank6g276_ok
theorem bank6i271_ok : all (radixH 6) (rowH 6 bank6) bank6i271=true := all_branch bank6i269_ok bank6i270_ok
theorem bank6i272_ok : all (radixH 6) (rowH 6 bank6) bank6i272=true := all_branch bank6i268_ok bank6i271_ok
theorem bank6i273_ok : all (radixH 6) (rowH 6 bank6) bank6i273=true := all_branch bank6g277_ok bank6g278_ok
theorem bank6i274_ok : all (radixH 6) (rowH 6 bank6) bank6i274=true := all_branch bank6g279_ok bank6g280_ok
theorem bank6i275_ok : all (radixH 6) (rowH 6 bank6) bank6i275=true := all_branch bank6i273_ok bank6i274_ok
theorem bank6i276_ok : all (radixH 6) (rowH 6 bank6) bank6i276=true := all_branch bank6g281_ok bank6g282_ok
theorem bank6i277_ok : all (radixH 6) (rowH 6 bank6) bank6i277=true := all_branch bank6g283_ok bank6g284_ok
theorem bank6i278_ok : all (radixH 6) (rowH 6 bank6) bank6i278=true := all_branch bank6i276_ok bank6i277_ok
theorem bank6i279_ok : all (radixH 6) (rowH 6 bank6) bank6i279=true := all_branch bank6i275_ok bank6i278_ok
theorem bank6i280_ok : all (radixH 6) (rowH 6 bank6) bank6i280=true := all_branch bank6i272_ok bank6i279_ok
theorem bank6i281_ok : all (radixH 6) (rowH 6 bank6) bank6i281=true := all_branch bank6i266_ok bank6i280_ok
theorem bank6i282_ok : all (radixH 6) (rowH 6 bank6) bank6i282=true := all_branch bank6i253_ok bank6i281_ok
theorem bank6i283_ok : all (radixH 6) (rowH 6 bank6) bank6i283=true := all_branch bank6g286_ok bank6g287_ok
theorem bank6i284_ok : all (radixH 6) (rowH 6 bank6) bank6i284=true := all_branch bank6g285_ok bank6i283_ok
theorem bank6i285_ok : all (radixH 6) (rowH 6 bank6) bank6i285=true := all_branch bank6g288_ok bank6g289_ok
theorem bank6i286_ok : all (radixH 6) (rowH 6 bank6) bank6i286=true := all_branch bank6g290_ok bank6g291_ok
theorem bank6i287_ok : all (radixH 6) (rowH 6 bank6) bank6i287=true := all_branch bank6i285_ok bank6i286_ok
theorem bank6i288_ok : all (radixH 6) (rowH 6 bank6) bank6i288=true := all_branch bank6i284_ok bank6i287_ok
theorem bank6i289_ok : all (radixH 6) (rowH 6 bank6) bank6i289=true := all_branch bank6g293_ok bank6g294_ok
theorem bank6i290_ok : all (radixH 6) (rowH 6 bank6) bank6i290=true := all_branch bank6g292_ok bank6i289_ok
theorem bank6i291_ok : all (radixH 6) (rowH 6 bank6) bank6i291=true := all_branch bank6g295_ok bank6g296_ok
theorem bank6i292_ok : all (radixH 6) (rowH 6 bank6) bank6i292=true := all_branch bank6g297_ok bank6g298_ok
theorem bank6i293_ok : all (radixH 6) (rowH 6 bank6) bank6i293=true := all_branch bank6i291_ok bank6i292_ok
theorem bank6i294_ok : all (radixH 6) (rowH 6 bank6) bank6i294=true := all_branch bank6i290_ok bank6i293_ok
theorem bank6i295_ok : all (radixH 6) (rowH 6 bank6) bank6i295=true := all_branch bank6i288_ok bank6i294_ok
theorem bank6i296_ok : all (radixH 6) (rowH 6 bank6) bank6i296=true := all_branch bank6g300_ok bank6g301_ok
theorem bank6i297_ok : all (radixH 6) (rowH 6 bank6) bank6i297=true := all_branch bank6g299_ok bank6i296_ok
theorem bank6i298_ok : all (radixH 6) (rowH 6 bank6) bank6i298=true := all_branch bank6g302_ok bank6g303_ok
theorem bank6i299_ok : all (radixH 6) (rowH 6 bank6) bank6i299=true := all_branch bank6g304_ok bank6g305_ok
theorem bank6i300_ok : all (radixH 6) (rowH 6 bank6) bank6i300=true := all_branch bank6i298_ok bank6i299_ok
theorem bank6i301_ok : all (radixH 6) (rowH 6 bank6) bank6i301=true := all_branch bank6i297_ok bank6i300_ok
theorem bank6i302_ok : all (radixH 6) (rowH 6 bank6) bank6i302=true := all_branch bank6g307_ok bank6g308_ok
theorem bank6i303_ok : all (radixH 6) (rowH 6 bank6) bank6i303=true := all_branch bank6g306_ok bank6i302_ok
theorem bank6i304_ok : all (radixH 6) (rowH 6 bank6) bank6i304=true := all_branch bank6g309_ok bank6g310_ok
theorem bank6i305_ok : all (radixH 6) (rowH 6 bank6) bank6i305=true := all_branch bank6g311_ok bank6g312_ok
theorem bank6i306_ok : all (radixH 6) (rowH 6 bank6) bank6i306=true := all_branch bank6i304_ok bank6i305_ok
theorem bank6i307_ok : all (radixH 6) (rowH 6 bank6) bank6i307=true := all_branch bank6i303_ok bank6i306_ok
theorem bank6i308_ok : all (radixH 6) (rowH 6 bank6) bank6i308=true := all_branch bank6i301_ok bank6i307_ok
theorem bank6i309_ok : all (radixH 6) (rowH 6 bank6) bank6i309=true := all_branch bank6i295_ok bank6i308_ok
theorem bank6i310_ok : all (radixH 6) (rowH 6 bank6) bank6i310=true := all_branch bank6g314_ok bank6g315_ok
theorem bank6i311_ok : all (radixH 6) (rowH 6 bank6) bank6i311=true := all_branch bank6g313_ok bank6i310_ok
theorem bank6i312_ok : all (radixH 6) (rowH 6 bank6) bank6i312=true := all_branch bank6g316_ok bank6g317_ok
theorem bank6i313_ok : all (radixH 6) (rowH 6 bank6) bank6i313=true := all_branch bank6g318_ok bank6g319_ok
theorem bank6i314_ok : all (radixH 6) (rowH 6 bank6) bank6i314=true := all_branch bank6i312_ok bank6i313_ok
theorem bank6i315_ok : all (radixH 6) (rowH 6 bank6) bank6i315=true := all_branch bank6i311_ok bank6i314_ok
theorem bank6i316_ok : all (radixH 6) (rowH 6 bank6) bank6i316=true := all_branch bank6g321_ok bank6g322_ok
theorem bank6i317_ok : all (radixH 6) (rowH 6 bank6) bank6i317=true := all_branch bank6g320_ok bank6i316_ok
theorem bank6i318_ok : all (radixH 6) (rowH 6 bank6) bank6i318=true := all_branch bank6g323_ok bank6g324_ok
theorem bank6i319_ok : all (radixH 6) (rowH 6 bank6) bank6i319=true := all_branch bank6g325_ok bank6g326_ok
theorem bank6i320_ok : all (radixH 6) (rowH 6 bank6) bank6i320=true := all_branch bank6i318_ok bank6i319_ok
theorem bank6i321_ok : all (radixH 6) (rowH 6 bank6) bank6i321=true := all_branch bank6i317_ok bank6i320_ok
theorem bank6i322_ok : all (radixH 6) (rowH 6 bank6) bank6i322=true := all_branch bank6i315_ok bank6i321_ok
theorem bank6i323_ok : all (radixH 6) (rowH 6 bank6) bank6i323=true := all_branch bank6g328_ok bank6g329_ok
theorem bank6i324_ok : all (radixH 6) (rowH 6 bank6) bank6i324=true := all_branch bank6g327_ok bank6i323_ok
theorem bank6i325_ok : all (radixH 6) (rowH 6 bank6) bank6i325=true := all_branch bank6g330_ok bank6g331_ok
theorem bank6i326_ok : all (radixH 6) (rowH 6 bank6) bank6i326=true := all_branch bank6g332_ok bank6g333_ok
theorem bank6i327_ok : all (radixH 6) (rowH 6 bank6) bank6i327=true := all_branch bank6i325_ok bank6i326_ok
theorem bank6i328_ok : all (radixH 6) (rowH 6 bank6) bank6i328=true := all_branch bank6i324_ok bank6i327_ok
theorem bank6i329_ok : all (radixH 6) (rowH 6 bank6) bank6i329=true := all_branch bank6g334_ok bank6g335_ok
theorem bank6i330_ok : all (radixH 6) (rowH 6 bank6) bank6i330=true := all_branch bank6g336_ok bank6g337_ok
theorem bank6i331_ok : all (radixH 6) (rowH 6 bank6) bank6i331=true := all_branch bank6i329_ok bank6i330_ok
theorem bank6i332_ok : all (radixH 6) (rowH 6 bank6) bank6i332=true := all_branch bank6g338_ok bank6g339_ok
theorem bank6i333_ok : all (radixH 6) (rowH 6 bank6) bank6i333=true := all_branch bank6g340_ok bank6g341_ok
theorem bank6i334_ok : all (radixH 6) (rowH 6 bank6) bank6i334=true := all_branch bank6i332_ok bank6i333_ok
theorem bank6i335_ok : all (radixH 6) (rowH 6 bank6) bank6i335=true := all_branch bank6i331_ok bank6i334_ok
theorem bank6i336_ok : all (radixH 6) (rowH 6 bank6) bank6i336=true := all_branch bank6i328_ok bank6i335_ok
theorem bank6i337_ok : all (radixH 6) (rowH 6 bank6) bank6i337=true := all_branch bank6i322_ok bank6i336_ok
theorem bank6i338_ok : all (radixH 6) (rowH 6 bank6) bank6i338=true := all_branch bank6i309_ok bank6i337_ok
theorem bank6i339_ok : all (radixH 6) (rowH 6 bank6) bank6i339=true := all_branch bank6i282_ok bank6i338_ok
theorem bank6i340_ok : all (radixH 6) (rowH 6 bank6) bank6i340=true := all_branch bank6g343_ok bank6g344_ok
theorem bank6i341_ok : all (radixH 6) (rowH 6 bank6) bank6i341=true := all_branch bank6g342_ok bank6i340_ok
theorem bank6i342_ok : all (radixH 6) (rowH 6 bank6) bank6i342=true := all_branch bank6g345_ok bank6g346_ok
theorem bank6i343_ok : all (radixH 6) (rowH 6 bank6) bank6i343=true := all_branch bank6g347_ok bank6g348_ok
theorem bank6i344_ok : all (radixH 6) (rowH 6 bank6) bank6i344=true := all_branch bank6i342_ok bank6i343_ok
theorem bank6i345_ok : all (radixH 6) (rowH 6 bank6) bank6i345=true := all_branch bank6i341_ok bank6i344_ok
theorem bank6i346_ok : all (radixH 6) (rowH 6 bank6) bank6i346=true := all_branch bank6g350_ok bank6g351_ok
theorem bank6i347_ok : all (radixH 6) (rowH 6 bank6) bank6i347=true := all_branch bank6g349_ok bank6i346_ok
theorem bank6i348_ok : all (radixH 6) (rowH 6 bank6) bank6i348=true := all_branch bank6g352_ok bank6g353_ok
theorem bank6i349_ok : all (radixH 6) (rowH 6 bank6) bank6i349=true := all_branch bank6g354_ok bank6g355_ok
theorem bank6i350_ok : all (radixH 6) (rowH 6 bank6) bank6i350=true := all_branch bank6i348_ok bank6i349_ok
theorem bank6i351_ok : all (radixH 6) (rowH 6 bank6) bank6i351=true := all_branch bank6i347_ok bank6i350_ok
theorem bank6i352_ok : all (radixH 6) (rowH 6 bank6) bank6i352=true := all_branch bank6i345_ok bank6i351_ok
theorem bank6i353_ok : all (radixH 6) (rowH 6 bank6) bank6i353=true := all_branch bank6g357_ok bank6g358_ok
theorem bank6i354_ok : all (radixH 6) (rowH 6 bank6) bank6i354=true := all_branch bank6g356_ok bank6i353_ok
theorem bank6i355_ok : all (radixH 6) (rowH 6 bank6) bank6i355=true := all_branch bank6g359_ok bank6g360_ok
theorem bank6i356_ok : all (radixH 6) (rowH 6 bank6) bank6i356=true := all_branch bank6g361_ok bank6g362_ok
theorem bank6i357_ok : all (radixH 6) (rowH 6 bank6) bank6i357=true := all_branch bank6i355_ok bank6i356_ok
theorem bank6i358_ok : all (radixH 6) (rowH 6 bank6) bank6i358=true := all_branch bank6i354_ok bank6i357_ok
theorem bank6i359_ok : all (radixH 6) (rowH 6 bank6) bank6i359=true := all_branch bank6g364_ok bank6g365_ok
theorem bank6i360_ok : all (radixH 6) (rowH 6 bank6) bank6i360=true := all_branch bank6g363_ok bank6i359_ok
theorem bank6i361_ok : all (radixH 6) (rowH 6 bank6) bank6i361=true := all_branch bank6g366_ok bank6g367_ok
theorem bank6i362_ok : all (radixH 6) (rowH 6 bank6) bank6i362=true := all_branch bank6g368_ok bank6g369_ok
theorem bank6i363_ok : all (radixH 6) (rowH 6 bank6) bank6i363=true := all_branch bank6i361_ok bank6i362_ok
theorem bank6i364_ok : all (radixH 6) (rowH 6 bank6) bank6i364=true := all_branch bank6i360_ok bank6i363_ok
theorem bank6i365_ok : all (radixH 6) (rowH 6 bank6) bank6i365=true := all_branch bank6i358_ok bank6i364_ok
theorem bank6i366_ok : all (radixH 6) (rowH 6 bank6) bank6i366=true := all_branch bank6i352_ok bank6i365_ok
theorem bank6i367_ok : all (radixH 6) (rowH 6 bank6) bank6i367=true := all_branch bank6g371_ok bank6g372_ok
theorem bank6i368_ok : all (radixH 6) (rowH 6 bank6) bank6i368=true := all_branch bank6g370_ok bank6i367_ok
theorem bank6i369_ok : all (radixH 6) (rowH 6 bank6) bank6i369=true := all_branch bank6g373_ok bank6g374_ok
theorem bank6i370_ok : all (radixH 6) (rowH 6 bank6) bank6i370=true := all_branch bank6g375_ok bank6g376_ok
theorem bank6i371_ok : all (radixH 6) (rowH 6 bank6) bank6i371=true := all_branch bank6i369_ok bank6i370_ok
theorem bank6i372_ok : all (radixH 6) (rowH 6 bank6) bank6i372=true := all_branch bank6i368_ok bank6i371_ok
theorem bank6i373_ok : all (radixH 6) (rowH 6 bank6) bank6i373=true := all_branch bank6g378_ok bank6g379_ok
theorem bank6i374_ok : all (radixH 6) (rowH 6 bank6) bank6i374=true := all_branch bank6g377_ok bank6i373_ok
theorem bank6i375_ok : all (radixH 6) (rowH 6 bank6) bank6i375=true := all_branch bank6g380_ok bank6g381_ok
theorem bank6i376_ok : all (radixH 6) (rowH 6 bank6) bank6i376=true := all_branch bank6g382_ok bank6g383_ok
theorem bank6i377_ok : all (radixH 6) (rowH 6 bank6) bank6i377=true := all_branch bank6i375_ok bank6i376_ok
theorem bank6i378_ok : all (radixH 6) (rowH 6 bank6) bank6i378=true := all_branch bank6i374_ok bank6i377_ok
theorem bank6i379_ok : all (radixH 6) (rowH 6 bank6) bank6i379=true := all_branch bank6i372_ok bank6i378_ok
theorem bank6i380_ok : all (radixH 6) (rowH 6 bank6) bank6i380=true := all_branch bank6g385_ok bank6g386_ok
theorem bank6i381_ok : all (radixH 6) (rowH 6 bank6) bank6i381=true := all_branch bank6g384_ok bank6i380_ok
theorem bank6i382_ok : all (radixH 6) (rowH 6 bank6) bank6i382=true := all_branch bank6g387_ok bank6g388_ok
theorem bank6i383_ok : all (radixH 6) (rowH 6 bank6) bank6i383=true := all_branch bank6g389_ok bank6g390_ok
theorem bank6i384_ok : all (radixH 6) (rowH 6 bank6) bank6i384=true := all_branch bank6i382_ok bank6i383_ok
theorem bank6i385_ok : all (radixH 6) (rowH 6 bank6) bank6i385=true := all_branch bank6i381_ok bank6i384_ok
theorem bank6i386_ok : all (radixH 6) (rowH 6 bank6) bank6i386=true := all_branch bank6g391_ok bank6g392_ok
theorem bank6i387_ok : all (radixH 6) (rowH 6 bank6) bank6i387=true := all_branch bank6g393_ok bank6g394_ok
theorem bank6i388_ok : all (radixH 6) (rowH 6 bank6) bank6i388=true := all_branch bank6i386_ok bank6i387_ok
theorem bank6i389_ok : all (radixH 6) (rowH 6 bank6) bank6i389=true := all_branch bank6g395_ok bank6g396_ok
theorem bank6i390_ok : all (radixH 6) (rowH 6 bank6) bank6i390=true := all_branch bank6g397_ok bank6g398_ok
theorem bank6i391_ok : all (radixH 6) (rowH 6 bank6) bank6i391=true := all_branch bank6i389_ok bank6i390_ok
theorem bank6i392_ok : all (radixH 6) (rowH 6 bank6) bank6i392=true := all_branch bank6i388_ok bank6i391_ok
theorem bank6i393_ok : all (radixH 6) (rowH 6 bank6) bank6i393=true := all_branch bank6i385_ok bank6i392_ok
theorem bank6i394_ok : all (radixH 6) (rowH 6 bank6) bank6i394=true := all_branch bank6i379_ok bank6i393_ok
theorem bank6i395_ok : all (radixH 6) (rowH 6 bank6) bank6i395=true := all_branch bank6i366_ok bank6i394_ok
theorem bank6i396_ok : all (radixH 6) (rowH 6 bank6) bank6i396=true := all_branch bank6g400_ok bank6g401_ok
theorem bank6i397_ok : all (radixH 6) (rowH 6 bank6) bank6i397=true := all_branch bank6g399_ok bank6i396_ok
theorem bank6i398_ok : all (radixH 6) (rowH 6 bank6) bank6i398=true := all_branch bank6g402_ok bank6g403_ok
theorem bank6i399_ok : all (radixH 6) (rowH 6 bank6) bank6i399=true := all_branch bank6g404_ok bank6g405_ok
theorem bank6i400_ok : all (radixH 6) (rowH 6 bank6) bank6i400=true := all_branch bank6i398_ok bank6i399_ok
theorem bank6i401_ok : all (radixH 6) (rowH 6 bank6) bank6i401=true := all_branch bank6i397_ok bank6i400_ok
theorem bank6i402_ok : all (radixH 6) (rowH 6 bank6) bank6i402=true := all_branch bank6g407_ok bank6g408_ok
theorem bank6i403_ok : all (radixH 6) (rowH 6 bank6) bank6i403=true := all_branch bank6g406_ok bank6i402_ok
theorem bank6i404_ok : all (radixH 6) (rowH 6 bank6) bank6i404=true := all_branch bank6g409_ok bank6g410_ok
theorem bank6i405_ok : all (radixH 6) (rowH 6 bank6) bank6i405=true := all_branch bank6g411_ok bank6g412_ok
theorem bank6i406_ok : all (radixH 6) (rowH 6 bank6) bank6i406=true := all_branch bank6i404_ok bank6i405_ok
theorem bank6i407_ok : all (radixH 6) (rowH 6 bank6) bank6i407=true := all_branch bank6i403_ok bank6i406_ok
theorem bank6i408_ok : all (radixH 6) (rowH 6 bank6) bank6i408=true := all_branch bank6i401_ok bank6i407_ok
theorem bank6i409_ok : all (radixH 6) (rowH 6 bank6) bank6i409=true := all_branch bank6g414_ok bank6g415_ok
theorem bank6i410_ok : all (radixH 6) (rowH 6 bank6) bank6i410=true := all_branch bank6g413_ok bank6i409_ok
theorem bank6i411_ok : all (radixH 6) (rowH 6 bank6) bank6i411=true := all_branch bank6g416_ok bank6g417_ok
theorem bank6i412_ok : all (radixH 6) (rowH 6 bank6) bank6i412=true := all_branch bank6g418_ok bank6g419_ok
theorem bank6i413_ok : all (radixH 6) (rowH 6 bank6) bank6i413=true := all_branch bank6i411_ok bank6i412_ok
theorem bank6i414_ok : all (radixH 6) (rowH 6 bank6) bank6i414=true := all_branch bank6i410_ok bank6i413_ok
theorem bank6i415_ok : all (radixH 6) (rowH 6 bank6) bank6i415=true := all_branch bank6g420_ok bank6g421_ok
theorem bank6i416_ok : all (radixH 6) (rowH 6 bank6) bank6i416=true := all_branch bank6g422_ok bank6g423_ok
theorem bank6i417_ok : all (radixH 6) (rowH 6 bank6) bank6i417=true := all_branch bank6i415_ok bank6i416_ok
theorem bank6i418_ok : all (radixH 6) (rowH 6 bank6) bank6i418=true := all_branch bank6g424_ok bank6g425_ok
theorem bank6i419_ok : all (radixH 6) (rowH 6 bank6) bank6i419=true := all_branch bank6g426_ok bank6g427_ok
theorem bank6i420_ok : all (radixH 6) (rowH 6 bank6) bank6i420=true := all_branch bank6i418_ok bank6i419_ok
theorem bank6i421_ok : all (radixH 6) (rowH 6 bank6) bank6i421=true := all_branch bank6i417_ok bank6i420_ok
theorem bank6i422_ok : all (radixH 6) (rowH 6 bank6) bank6i422=true := all_branch bank6i414_ok bank6i421_ok
theorem bank6i423_ok : all (radixH 6) (rowH 6 bank6) bank6i423=true := all_branch bank6i408_ok bank6i422_ok
theorem bank6i424_ok : all (radixH 6) (rowH 6 bank6) bank6i424=true := all_branch bank6g429_ok bank6g430_ok
theorem bank6i425_ok : all (radixH 6) (rowH 6 bank6) bank6i425=true := all_branch bank6g428_ok bank6i424_ok
theorem bank6i426_ok : all (radixH 6) (rowH 6 bank6) bank6i426=true := all_branch bank6g431_ok bank6g432_ok
theorem bank6i427_ok : all (radixH 6) (rowH 6 bank6) bank6i427=true := all_branch bank6g433_ok bank6g434_ok
theorem bank6i428_ok : all (radixH 6) (rowH 6 bank6) bank6i428=true := all_branch bank6i426_ok bank6i427_ok
theorem bank6i429_ok : all (radixH 6) (rowH 6 bank6) bank6i429=true := all_branch bank6i425_ok bank6i428_ok
theorem bank6i430_ok : all (radixH 6) (rowH 6 bank6) bank6i430=true := all_branch bank6g436_ok bank6g437_ok
theorem bank6i431_ok : all (radixH 6) (rowH 6 bank6) bank6i431=true := all_branch bank6g435_ok bank6i430_ok
theorem bank6i432_ok : all (radixH 6) (rowH 6 bank6) bank6i432=true := all_branch bank6g438_ok bank6g439_ok
theorem bank6i433_ok : all (radixH 6) (rowH 6 bank6) bank6i433=true := all_branch bank6g440_ok bank6g441_ok
theorem bank6i434_ok : all (radixH 6) (rowH 6 bank6) bank6i434=true := all_branch bank6i432_ok bank6i433_ok
theorem bank6i435_ok : all (radixH 6) (rowH 6 bank6) bank6i435=true := all_branch bank6i431_ok bank6i434_ok
theorem bank6i436_ok : all (radixH 6) (rowH 6 bank6) bank6i436=true := all_branch bank6i429_ok bank6i435_ok
theorem bank6i437_ok : all (radixH 6) (rowH 6 bank6) bank6i437=true := all_branch bank6g443_ok bank6g444_ok
theorem bank6i438_ok : all (radixH 6) (rowH 6 bank6) bank6i438=true := all_branch bank6g442_ok bank6i437_ok
theorem bank6i439_ok : all (radixH 6) (rowH 6 bank6) bank6i439=true := all_branch bank6g445_ok bank6g446_ok
theorem bank6i440_ok : all (radixH 6) (rowH 6 bank6) bank6i440=true := all_branch bank6g447_ok bank6g448_ok
theorem bank6i441_ok : all (radixH 6) (rowH 6 bank6) bank6i441=true := all_branch bank6i439_ok bank6i440_ok
theorem bank6i442_ok : all (radixH 6) (rowH 6 bank6) bank6i442=true := all_branch bank6i438_ok bank6i441_ok
theorem bank6i443_ok : all (radixH 6) (rowH 6 bank6) bank6i443=true := all_branch bank6g449_ok bank6g450_ok
theorem bank6i444_ok : all (radixH 6) (rowH 6 bank6) bank6i444=true := all_branch bank6g451_ok bank6g452_ok
theorem bank6i445_ok : all (radixH 6) (rowH 6 bank6) bank6i445=true := all_branch bank6i443_ok bank6i444_ok
theorem bank6i446_ok : all (radixH 6) (rowH 6 bank6) bank6i446=true := all_branch bank6g453_ok bank6g454_ok
theorem bank6i447_ok : all (radixH 6) (rowH 6 bank6) bank6i447=true := all_branch bank6g455_ok bank6g456_ok
theorem bank6i448_ok : all (radixH 6) (rowH 6 bank6) bank6i448=true := all_branch bank6i446_ok bank6i447_ok
theorem bank6i449_ok : all (radixH 6) (rowH 6 bank6) bank6i449=true := all_branch bank6i445_ok bank6i448_ok
theorem bank6i450_ok : all (radixH 6) (rowH 6 bank6) bank6i450=true := all_branch bank6i442_ok bank6i449_ok
theorem bank6i451_ok : all (radixH 6) (rowH 6 bank6) bank6i451=true := all_branch bank6i436_ok bank6i450_ok
theorem bank6i452_ok : all (radixH 6) (rowH 6 bank6) bank6i452=true := all_branch bank6i423_ok bank6i451_ok
theorem bank6i453_ok : all (radixH 6) (rowH 6 bank6) bank6i453=true := all_branch bank6i395_ok bank6i452_ok
theorem bank6i454_ok : all (radixH 6) (rowH 6 bank6) bank6i454=true := all_branch bank6i339_ok bank6i453_ok
theorem bank6i455_ok : all (radixH 6) (rowH 6 bank6) bank6i455=true := all_branch bank6i226_ok bank6i454_ok
theorem h6_b3_insufficient (c : Fin 5) : ¬ CanWithCredit 6 3 (play (emptyBoard 5) c .black) := by
  apply no_strategy_at (H := 6) (B := 3) (t := bank6) (by decide) bank6i455_ok c
  fin_cases c <;> decide +kernel

/-- Upper bounds at exact per-height budgets extracted directly from the already-verified
    `Grand.Credit.Data` banks (no re-verification of any row required!). -/
theorem one_h2_edge : CanWithCredit 2 1 (play (emptyBoard 5) 0 .black) :=
  credit_real_at (k := 2) (b := 1) (op := 0) (t := Grand.Credit.Data.h2) (u := Grand.Credit.Data.hints2)
    (by decide) (by decide) Grand.Credit.Data.h2g0_ok (by decide +kernel)

theorem two_h4_center : CanWithCredit 4 2 (play (emptyBoard 5) 2 .black) :=
  credit_real_at (k := 4) (b := 2) (op := 2) (t := Grand.Credit.Data.h4) (u := Grand.Credit.Data.hints4)
    (by decide) (by decide) Grand.Credit.Data.h4i0_ok (by decide +kernel)

theorem four_h6_edge : CanWithCredit 6 4 (play (emptyBoard 5) 0 .black) :=
  credit_real_at (k := 6) (b := 4) (op := 0) (t := Grand.Credit.Data.h6) (u := Grand.Credit.Data.hints6)
    (by decide) (by decide) Grand.Credit.Data.h6i48_ok (by decide +kernel)

/-- **Exact Per-Height Optimum (`H = 2`, arbitrary opening)**: `0` active switches (via `B2`). -/
theorem optimal_h2 (b : Nat) :
    (∃ c : Fin 5, CanWithCredit 2 b (play (emptyBoard 5) c .black)) ↔ 0 ≤ b := by
  constructor
  · intro _; omega
  · intro _; exact ⟨2, monotone (Nat.zero_le b) zero_h2_center⟩

/-- **Exact Per-Height Optimum (`H = 2`, edge opening `B0`)**: `1` active switch. -/
theorem optimal_h2_edge (b : Nat) :
    CanWithCredit 2 b (play (emptyBoard 5) 0 .black) ↔ 1 ≤ b := by
  constructor
  · intro h; by_contra lt
    exact h2_b0_op0_insufficient (monotone (by omega) h)
  · intro le; exact monotone le one_h2_edge

/-- **Exact Per-Height Optimum (`H = 4`, arbitrary opening)**: `2` active switches (via `B2`). -/
theorem optimal_h4 (b : Nat) :
    (∃ c : Fin 5, CanWithCredit 4 b (play (emptyBoard 5) c .black)) ↔ 2 ≤ b := by
  constructor
  · rintro ⟨c, h⟩; by_contra lt
    exact h4_b1_insufficient c (monotone (by omega) h)
  · intro le; exact ⟨2, monotone le two_h4_center⟩

/-- **Exact Per-Height Optimum (`H = 6`, arbitrary opening)**: `4` active switches (via `B0`). -/
theorem optimal_h6 (b : Nat) :
    (∃ c : Fin 5, CanWithCredit 6 b (play (emptyBoard 5) c .black)) ↔ 4 ≤ b := by
  constructor
  · rintro ⟨c, h⟩; by_contra lt
    exact h6_b3_insufficient c (monotone (by omega) h)
  · intro le; exact ⟨0, monotone le four_h6_edge⟩

/-- **Exact Per-Height Optimum (`H = 8`, arbitrary opening)**: `5` active switches (via `B0`). -/
theorem optimal_h8 (b : Nat) :
    (∃ c : Fin 5, CanWithCredit 8 b (play (emptyBoard 5) c .black)) ↔ 5 ≤ b := by
  constructor
  · rintro ⟨c, h⟩; by_contra lt
    exact Grand.Switch.Data.four_insufficient c (monotone (by omega) h)
  · intro le; exact ⟨0, monotone le Grand.Credit.Data.five_h8⟩

#print axioms optimal_h2
#print axioms optimal_h2_edge
#print axioms optimal_h4
#print axioms optimal_h6
#print axioms optimal_h8
end Grand.SwitchSmall.Data
