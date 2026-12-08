from leaves import leaves

def celist():
    names = ['qrun_def', 'qfin_def', 'qbad_def', 'qw1_def', 'qnb_def', 'vbyte_def', 'pow2_code', 'RG_def', 'VG_def', 'MB_def',
             'qget_def', 'alim_def', 'abits_def', 'WADD_def', 'WSUB_def', 'WMUL_def', 'WDIV_def', 'WORD_def',
             'BAND_code', 'BOR_code', 'BXOR_code', 'qband_code', 'qbor_code', 'qbxor_code', 'sext_def',
             'asum_def', 'alog_def', 'anot_def', 'ains_def', 'afield_def', 'amask_def', 'arep_def', 'aesize_def', 'arot_def',
             'abfm_def', 'abfk_def', 'abfpos_def', 'abfsrc_def', 'aextr_def', 'ashift_def', 'aasr_def', 'aneg_def', 'aext_def',
             'asx_def', 'acs_def', 'aone_def', 'arev_code', 'alen_code', 'aclz_def', 'atwo_def', 'asdiv_def', 'asgn_code',
             'amag_def', 'adp3_code', 'aholds_code', 'aov_code', 'qrr_code', 'qld_code', 'aldv_def', 'qout_def', 'qR_def', 'qceq_code',
             'qvmin_code', 'qvl_code', 'qwinw_code', 'qrw_code', 'qminv_def', 'MIN_def', 'qbeq_def']
    names += [l['name'] + '_def' for l in leaves()]
    names += ['qvmov_def', 'qvceq_def', 'qvmn_def', 'qvminv_def', 'qvldr_def']
    return names
