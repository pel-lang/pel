theorem trip_ext: !x. awf x ==> decode (encode (Ext x)) = Ext x
proof
  apply ainstr_induct
  { intro; apply trip_Movw >> assumption }
  { intro; apply trip_AddI >> assumption }
  { intro; apply trip_LogI >> assumption }
  { intro; apply trip_Bfm >> assumption }
  { intro; apply trip_Extr >> assumption }
  { intro; apply trip_Pcrel >> assumption }
  { intro; apply trip_LogR >> assumption }
  { intro; apply trip_AddR >> assumption }
  { intro; apply trip_AddX >> assumption }
  { intro; apply trip_Adc >> assumption }
  { intro; apply trip_Ccmp >> assumption }
  { intro; apply trip_Csel >> assumption }
  { intro; apply trip_Dp1 >> assumption }
  { intro; apply trip_Dp2 >> assumption }
  { intro; apply trip_Dp3 >> assumption }
  { intro; apply trip_Bcond >> assumption }
  { intro; apply trip_Bl >> assumption }
  { intro; apply trip_Breg >> assumption }
  { intro; apply trip_Cbr >> assumption }
  { intro; apply trip_Tbr >> assumption }
  { intro; apply trip_Ldst >> assumption }
  { intro; apply trip_Ldsr >> assumption }
  { intro; apply trip_Ldlit >> assumption }
  { intro; apply trip_Ldp >> assumption }
qed
