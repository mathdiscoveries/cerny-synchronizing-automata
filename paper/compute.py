"""Hermetic zero-float computation driver for Cerny synchronizing automata."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from pathlib import Path
import sys

# First Party
_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from ouropen_emit import Emitter
from verifiers import cerny_certificates as cc


def main() -> None:
    """Execute all exact checks and emit verified manuscript values."""
    e = Emitter()
    res = cc.run_all_certificates(eulerian_max_n=6, avoiding_max_n=5, sink_max_n=5)

    sos = res['cubic_sos']
    lp = res['lp_three_regime']
    cw = res['cw_sporadics']
    av = res['sc_avoiding']
    eu = res['eulerian']
    sp = res['spectra']
    sk = res['sinks']

    shitov_c = sos['shitov_const']
    e.check('shitov_exact_fraction', shitov_c == Fraction(8257, 49923))
    e.check('n159_beats_pin_frankl', lp['n159_poly'] < lp['n159_pf'])
    e.check('n158_below_pin_frankl_false', lp['n158_pf'] < lp['n158_poly'])
    e.check('n1000_dual_exceeds_one_sixth', lp['dual_1000'] > lp['one_sixth_1000'])

    # Cubic SOS & Shitov constant derived values
    unred_den = sos['unred_den']
    unred_num = sos['unred_num']
    h_val = sos['shitov_h']
    dec_6 = (shitov_c.numerator * 1000000 + shitov_c.denominator // 2) // shitov_c.denominator
    e.emit('shitov_num', shitov_c.numerator, note='Reduced numerator of Shitov constant')
    e.emit('shitov_den', shitov_c.denominator, note='Reduced denominator of Shitov constant')
    e.emit('shitov_unred_num', unred_num, note='Unreduced numerator 798768 * B*')
    e.emit('shitov_unred_den', unred_den, note='Unreduced denominator from 7/48 + 2*15625/1597536')
    e.emit('shitov_gcd', sos['unred_gcd'], note='gcd(132112, 798768)')
    e.emit('shitov_typo_gcd', sos['typo_gcd'], note='gcd(132121, 798768) for transposed numerator check')
    e.emit('shitov_h_num', h_val.numerator, note='h = g*(1/2 - g) numerator')
    e.emit('shitov_h_den', h_val.denominator, note='h = g*(1/2 - g) denominator')
    e.emit('shitov_dec', f'0.{dec_6:06d}', note='Six-decimal outward-close summary of 8257/49923')

    # Finite primal k=20 (n = 5160)
    k20 = sos['primal_k20']
    e.emit('primal_k20_n', sos['primal_k20_n'], note='Finite primal state count 258 * 20')
    e.emit('primal_k20_num', k20.numerator, note='Exact primal ratio numerator at k = 20')
    e.emit('primal_k20_den', k20.denominator, note='Exact primal ratio denominator at k = 20')

    # Universal cubic crossovers, dual refutation, and unimodal bridge
    cross_1_5 = lp['poly_1_5_cross']
    bridge_upper = lp['bridge_upper']
    e.emit('poly_cross_1_5', cross_1_5, note='Permanent crossover n for +1/5 n^2 poly')
    e.emit('n158_pf', lp['n158_pf'], note='Pin-Frankl bound at n = 158')
    e.emit('n158_poly', lp['n158_poly'], note='Closed +1/5 n^2 poly at n = 158')
    e.emit('n159_poly', lp['n159_poly'], note='Closed +1/5 n^2 poly at n = 159')
    e.emit('n159_pf', lp['n159_pf'], note='Pin-Frankl bound at n = 159')
    e.emit('n159_margin', lp['n159_pf'] - lp['n159_poly'], note='Pin-Frankl minus poly at n = 159')
    e.emit('szykula_poly_cross', lp['szykula_poly_cross'], note='Szykula Theorem 11 crossover n')
    e.emit('poly_cross_7_5', lp['poly_7_5_cross'], note='Coarse +7/5 n^2 poly crossover n')
    e.emit('l10_first', lp['l10_crossovers'][0], note='Earliest Szykula Lemma 10 crossover n')
    e.emit('l10_perm', lp['l10_crossovers'][1], note='Permanent Szykula Lemma 10 crossover n')
    e.emit('tel_first', lp['tel_crossovers'][0], note='Earliest sharpened telescoping crossover n')
    e.emit('tel_perm', lp['tel_crossovers'][1], note='Permanent sharpened telescoping crossover n')
    e.emit('tel_159', cc.telescoping_dual_bound(cross_1_5), note='Sharpened telescoping dual at n = 159')
    e.emit('lp_first', lp['lp_crossovers'][0], note='Earliest coupled LP crossover n')
    e.emit('lp_perm', lp['lp_crossovers'][1], note='Permanent coupled LP crossover n')
    e.emit('lp_n15_val', lp['lp_table'][15]['lp'], note='Coupled LP value at n = 15')
    e.emit('lp_n15_pf', lp['lp_table'][15]['pf'], note='Pin-Frankl bound at n = 15')
    e.emit('lp_n25_val', lp['lp_table'][25]['lp'], note='Coupled LP value at n = 25')
    e.emit('lp_n25_pf', lp['lp_table'][25]['pf'], note='Pin-Frankl bound at n = 25')
    e.emit('dual_1000', lp['dual_1000'], note='Un-capped telescoping dual floor at n = 1000')
    e.emit('one_sixth_1000', lp['one_sixth_1000'], note='Candidate +1/6 n^2 floor at n = 1000')
    e.emit('one_fifth_1000', lp['one_fifth_1000'], note='Proved +1/5 n^2 floor at n = 1000')
    e.emit('dual_1000_excess', lp['dual_1000'] - lp['one_sixth_1000'], note='Dual excess above +1/6 n^2 at n = 1000')
    e.emit('bridge_count', bridge_upper - cross_1_5 + 1, note='Count of integers in [159, 842] unimodal bridge')
    e.emit('min_slack_n', lp['min_slack_n'], note='Minimum quadratic beta0 slack state count n')

    # Q-RREF & 2^m parity bounds (n = 4..64)
    for n_val in (4, 5, 6, 7, 8, 9, 10, 16, 32, 64):
        e.emit(f'kari_{n_val}', cc.kari_eulerian_bound(n_val), note=f'Kari bound at n = {n_val}')
        e.emit(f'szy26_raw_{n_val}', cc.szykula26_cor20_discrete(n_val), note=f'Szykula 2026 Cor. 20 discrete bound at n = {n_val}')
        e.emit(f'eul_raw_{n_val}', cc.eulerian_pivot2a_bound(n_val), note=f'Pre-parity Q-RREF Pivot 2A Eulerian bound at n = {n_val}')
        e.emit(f'eul_{n_val}', cc.eulerian_pow2_bound(n_val), note=f'Eulerian reset bound with 2^m parity (Theorem 18, Proposition 19) at n = {n_val}')
        e.emit(f'szy_av_{n_val}', cc.szykula_avoiding_bound(n_val), note=f'Szykula avoiding bound at n = {n_val}')
        e.emit(f'av_{n_val}', cc.avoiding_pivot_bound(n_val), note=f'Avoiding bound (Proposition 20) at n = {n_val}')

    # C_n, W_n, and 8 sporadics
    c8_cor = cw['cerny'][8]['coranks']
    e.emit('c8_rt', cw['cerny'][8]['rt'], note='Reset threshold of C_8')
    e.emit('c8_sum', cw['cerny'][8]['sum_cmax'], note='Sum_{k=2}^8 c_max(C_8, k)')
    for idx_c in range(1, 7):
        e.emit(f'c8_lam_{idx_c}', c8_cor[idx_c], note=f'Corank threshold lambda_{idx_c}(C_8)')
    e.check('cerny_sum_rank_wall_small', all(cw['cerny'][n_v]['sum_cmax'] > (n_v - 1) ** 2 for n_v in range(4, 10)))
    e.check('wielandt_sum_gt_rt_small', all(cw['wielandt'][n_v]['sum_cmax'] > cw['wielandt'][n_v]['rt'] for n_v in range(4, 9)))
    e.emit('w8_rt', cw['wielandt'][8]['rt'], note='Reset threshold of W_8')
    e.emit('w8_sum', cw['wielandt'][8]['sum_cmax'], note='Sum_{k=2}^8 c_max(W_8, k)')
    e.emit('k6_rt', cw['sporadics']['Kari_K6']['rt'], note='Reset threshold of Kari K_6')
    e.emit('k6_sum', cw['sporadics']['Kari_K6']['sum_cmax'], note='Sum c_max(K_6)')
    e.emit('k6_lam4', cw['sporadics']['Kari_K6']['coranks'][4], note='Corank threshold lambda_4(K_6)')
    e.emit('k6_emax', cw['sporadics']['Kari_K6']['max_emax'], note='Max extension threshold of K_6')
    e.emit('r5_rt', cw['sporadics']['Roman_R5']['rt'], note='Reset threshold of Roman R_5')
    e.emit('r5_sum', cw['sporadics']['Roman_R5']['sum_cmax'], note='Sum c_max(R_5)')
    e.emit('sporadics_count', len(cw['sporadics']), note='Count of non-Cerny irreducibly synchronizing extremals 3 <= n <= 6')

    # Censuses and sinks
    for n_val in (2, 3, 4, 5):
        m_at_sc = av['sc_avoiding'][n_val]['max_at']
        e.emit(f'sc_avoid_{n_val}', av['sc_avoiding'][n_val]['classes'], note=f'SC binary avoiding classes n={n_val}')
        e.emit(f'sc_max_at_{n_val}', m_at_sc, note=f'SC binary max at n={n_val}')
        e.emit(f'sc_ext_{n_val}', av['sc_avoiding'][n_val]['hist'][m_at_sc], note=f'SC binary extremal avoiding class count n={n_val}')
        e.emit(f'bin_sn_{n_val}', sp['binary_general'][n_val]['sn_labeled'], note=f'General binary S_n classes n={n_val}')
        e.emit(f'bin_sns2_{n_val}', sp['binary_general'][n_val]['sn_s2_unlabeled'], note=f'General binary S_n x S_2 classes n={n_val}')
    for n_val in (3, 4, 5, 6):
        e.emit(f'eul_cls_{n_val}', eu[n_val]['classes'], note=f'Binary Eulerian sync classes n={n_val}')
        e.emit(f'eul_max_{n_val}', eu[n_val]['max_rt'], note=f'Binary Eulerian max rt n={n_val}')
        e.emit(f'eul_max_at_{n_val}', eu[n_val]['max_at'], note=f'Binary Eulerian max at n={n_val}')
        e.emit(f'eul_ext_{n_val}', eu[n_val]['extremals'], note=f'Binary Eulerian extremal classes n={n_val}')
    e.emit('tern3_rt', av['tern3_rt'], note='Ternary n=3 avoiding witness rt')
    e.emit('tern3_at', av['tern3_max_at'], note='Ternary n=3 witness avoiding threshold')
    e.emit('martyugin7_rt', eu['martyugin7_rt'], note='Martyugin n=7 binary Eulerian rt')
    e.emit('n3_orb_total', sp['n3_orbits']['total'], note='Total reduced action-set orbits at n=3')
    e.emit('n3_orb_nonsync', sp['n3_orbits']['nonsync'], note='Non-synchronizing reduced orbits at n=3')
    e.emit('n3_orb_sync', sp['n3_orbits']['sync'], note='Synchronizing reduced orbits at n=3')
    e.emit('n3_orb_rt1', sp['n3_orbits']['rt1'], note='n=3 reduced orbits with rt=1')
    e.emit('n3_orb_rt2', sp['n3_orbits']['rt2'], note='n=3 reduced orbits with rt=2')
    e.emit('n3_orb_rt3', sp['n3_orbits']['rt3'], note='n=3 reduced orbits with rt=3')
    e.emit('n3_orb_rt4', sp['n3_orbits']['rt4'], note='n=3 reduced orbits with rt=4')
    e.emit('n3_irr4', sp['n3_orbits']['irr4'], note='n=3 irreducible synchronizing cores at rt=4')
    e.emit('n4_arb_rt9', sp['n4_arbitrary']['rt9'], note='n=4 arbitrary-alphabet reduced DFAs at rt=9')
    e.emit('n4_arb_rt8', sp['n4_arbitrary']['rt8'], note='n=4 arbitrary-alphabet reduced DFAs at rt=8')
    e.emit('n4_arb_irr9', sp['n4_arbitrary']['irr9'], note='n=4 irreducible cores at rt=9')
    e.emit('n4_arb_irr8', sp['n4_arbitrary']['irr8'], note='n=4 irreducible cores at rt=8')
    for a_sz in (2, 3, 4, 5):
        e.emit(f'n4_rt9_a{a_sz}', sp['n4_arbitrary']['rt9_by_alpha'][a_sz], note=f'n=4 reduced DFAs at rt=9 with alphabet size {a_sz}')
    e.emit('sink_bin_max_5', sk['binary_sink'][5], note='Exhaustive binary sink max rt at n=5')
    e.emit('sink_rys_5', sk['rystsov'][5], note='Rystsov sink ceiling n(n-1)/2 at n=5')
    e.emit('sink6_rt', sk['sink6_rt'], note='Binary n=6 sink witness rt')
    e.emit('sink_rys_6', sk['rystsov'][6], note='Rystsov sink ceiling n(n-1)/2 at n=6')

    e.save()


if __name__ == '__main__':
    main()
