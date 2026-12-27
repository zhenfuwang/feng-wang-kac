import FengWangKac.BoltzmannSectorMoments

/-! # Integrated Povzner drift and exact evolution of the logarithmic correction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

theorem SectorLaw.povzner_mean (hx : SectorLaw (lowEnergy K n) x)
    (hn : 2 ≤ n) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (hd : pairCap K n ≤ D) :
    expectation x (master ((full b γ).below D) ((lowEnergy K n).indicator (Pmoment R))) ≤
      -povznerLoss b * expectation x (Tmoment γ R) +
      povznerFactor b K * R^γ * expectation x (Bmoment R) := by
  have hs := lowEnergy_sector K n
  obtain ⟨ht,hb',_⟩ := hx.moments hs hγ hR
  have hi := master_L2_integrable (hard_bounded hb hγ D) (Lp.memLp x) (hs.psi_test hR)
  unfold expectation
  rw [← integral_const_mul,← integral_const_mul,← integral_add (ht.const_mul _) (hb'.const_mul _)]
  refine integral_mono_ae hi ((ht.const_mul _).add (hb'.const_mul _)) ?_
  filter_upwards [hx.nonneg,hx.support] with V hp hv
  by_cases hz : x V = 0
  · simp [hz]
  have he : (n:ℝ) + totalKinetic V ≤ K*n := by
    rw [totalKinetic,← energy_eq_momentumEnergy]
    exact hv hz
  rw [master_stable _ hd,indicator_of_mem (hv hz)]
  have h := mul_le_mul_of_nonneg_left (povzner hn hb hγ hγ' hR hK
    (by linarith [(Nat.cast_nonneg (α := ℝ) n)] : totalKinetic V ≤ K*n)) hp
  simpa only [mul_add,mul_left_comm (x V)] using h

theorem SectorLaw.test_eq (hx : SectorLaw S x) (G : Configuration n → ℝ) :
    (∫ V, S.indicator G V * x V) = expectation x G := by
  simp_rw [mul_comm (S.indicator G _)]
  exact integral_congr_ae (hx.truncate G)

theorem SectorLaw.test_balance (hx : SectorLaw S x) (hs : Sector S D)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hg : MemLp (S.indicator G) 2) (ht : 0 ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let J := fun r => expectation (X r) (master W (S.indicator G))
    Continuous J ∧ expectation (X t) G = expectation x G + ∫ r in (0:ℝ)..t, J r := by
  have he := master_weak hn hw x hg t
  rw [(hx.flow hs hn hw ht).test_eq G,hx.test_eq G] at he
  exact ⟨master_continuous hn hw x hg,he⟩

theorem SectorLaw.test_continuous (hx : SectorLaw S x) (hs : Sector S D)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hg : MemLp (S.indicator G) 2) :
    ContinuousOn (fun r => expectation ((particleForm hn hw).flow r x) G) (Ici 0) := by
  have hd := fun t => (master_derivative hn hw x hg t).continuousAt
  refine (continuous_iff_continuousAt.mpr hd).continuousOn.congr ?_
  exact fun t ht => ((hx.flow hs hn hw ht).test_eq G).symm

end FengWangKac.Boltzmann
