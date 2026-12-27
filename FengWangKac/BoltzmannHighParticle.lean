import FengWangKac.BoltzmannParticleLog
import FengWangKac.BoltzmannSectorMoments

/-! # Integrated high-energy logarithmic particle term for exchangeable laws -/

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
variable {p : Pair} {z : Event}

theorem pairSum_mean {g : Velocity → ℝ} (he : ExchangeableDensity F)
    (hi : Integrable (fun V => F V * g (V i))) (j : Fin n) :
    Integrable (fun V => F V * pairSum g (extract i j V)) ∧
    (∫ V, F V * pairSum g (extract i j V)) = 2 * expectation F (sampleMean g) := by
  have hj := marginal_integrable he hi j
  simp only [pairSum,extract,mul_add]
  refine ⟨hi.add'' hj,?_⟩
  rw [integral_add hi hj,(sampleMean_marginal he hi).2,two_mul]
  exact congrArg (marginalMean F i g + ·) (marginalMean_eq he j i g)

namespace SectorLaw

theorem hardWindow_int (hx : SectorLaw S x) (hs : Sector S M)
    (hγ : 0 < γ) (R : ℝ) (i : Fin n) :
    Integrable (fun V => x V * hardWindow γ R (V i)) := by
  obtain ⟨_,_,hd⟩ := hx.band
  refine hs.bounded_observable hd (C := hardTail γ R (M^2))
    ((measurable_hardTail γ R).comp (by fun_prop : Measurable (fun v : Velocity => ‖v‖^2))) ?_ i
  intro v hv
  rw [Function.comp_apply,abs_of_nonneg (hardTail_nonneg γ R (sq_nonneg _))]
  exact hardTail_mono hγ R (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg v) hv 2)

theorem energyWindow_int (hx : SectorLaw S x) (hs : Sector S M)
    (R : ℝ) (i : Fin n) :
    Integrable (fun V => x V * energyWindow R (V i)) := by
  obtain ⟨_,_,hd⟩ := hx.band
  refine hs.bounded_observable hd (C := M^2) (measurable_window R) ?_ i
  intro v hv
  rw [abs_of_nonneg (window_nonneg R v)]
  exact (tailEnergy_bounds R (sq_nonneg _)).2.trans (pow_le_pow_left₀ (norm_nonneg v) hv 2)

theorem high_logPair (hx : SectorLaw S x) (hs : Sector S M)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hij : i ≠ j) (hi : LogFinite (highRate b γ D R) x f hij) :
    logPair (highRate b γ D R) x (tensorDensity f) i j ≤
      2 * (highFactor b c C A * (expectation x (Tmoment γ R) +
        R^γ * expectation x (Bmoment R))) := by
  have hF := hx.entropy hs hf h
  obtain ⟨hu,hv⟩ := h.logPair_charge hf hF (high_bounded hb hγ D R) hij hi
  obtain ⟨ht,het⟩ := pairSum_mean hx.symmetric (hx.hardWindow_int hs hγ R i) j
  obtain ⟨hw,hew⟩ := pairSum_mean hx.symmetric (hx.energyWindow_int hs R i) j
  refine hv.trans ((integral_mono_ae hu
    ((ht.add'' (hw.const_mul (R^γ))).const_mul (highFactor b c C A)) ?_).trans_eq ?_)
  · filter_upwards [hx.nonneg] with V hV
    have he := mul_le_mul_of_nonneg_left (high_cost hb hγ hγ' hR h.exponent.le c C D
      (extract i j V)) hV
    linarith only [he]
  rw [integral_const_mul,integral_add ht (hw.const_mul _),integral_const_mul,het,hew]
  change _ = 2 * (highFactor b c C A * (expectation x (sampleMean (hardWindow γ R)) +
    R^γ * expectation x (sampleMean (energyWindow R))))
  ring

theorem high_particle (hx : SectorLaw S x) (hs : Sector S M) (hn : 2 ≤ n)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hi : FiniteProduction (highRate b γ D R) x f k) :
    normalization n * pairs (logPair (highRate b γ D R) x (tensorDensity f)) ≤
      highFactor b c C A * (expectation x (Tmoment γ R) + R^γ * expectation x (Bmoment R)) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have he := twice_normalization hn (fun _ _ hl =>
    logPair_common (highRate b γ D R) hx.symmetric hf hl.ne hij)
  exact le_of_mul_le_mul_left (he.le.trans
    (hx.high_logPair hs hf h hb hγ hγ' hR hij (hi.log_finite hij))) (by norm_num)

end SectorLaw
end FengWangKac.Boltzmann
