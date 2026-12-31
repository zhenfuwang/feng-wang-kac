import FengWangKac.BoltzmannHSExBarrier

/-! # Exponential moment bounds independent of the stopping time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem truncated (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hα : 0 < α) (hK : ∀ n, mean n α (u 0) < K) (N : ℕ) :
    ∀ t ∈ Icc 0 τ,
      mean (N+2) (cooling α (penalty b γ (Fisher.cubicCap (u 0)) K) t) (u t) < K := by
  have hp := penalty_pos b γ (Fisher.cubicCap (u 0)) K
  have hc {r} (hr : 0 ≤ r) := cooling_derivative hα hp hr
  apply barrier (mean_continuous hu
    (fun _ ht => (hc ht.1).continuousAt.continuousWithinAt) (N+2))
  · simpa [cooling] using hK (N+2)
  intro t ht hh
  have ht' := Ioo_subset_Icc_self ht
  have he := mean_derivative hu hb.folded hγ ht (hc ht.1.le) (N+1)
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht'
  have hl := production_reserve (hu.slice _ ht') hb.folded hγ hB
    (cooling_pos hα hp ht.1.le).le hh.le
  refine ⟨_,?_,he⟩
  unfold production at hl
  linarith only [hl]

theorem initial (hf : Datum f C a L) :
    ∃ K > (0:ℝ), ∀ n, mean n (a/2) f < K := by
  let g := bell (C * exp (a/2)) (a/2)
  have hi : Integrable g := (gaussian_integrable_velocity (half_pos hf.decay)).const_mul _
  refine ⟨1 + |∫ v, g v|,by positivity,fun n => ?_⟩
  have hf' := hf.slice
  have hw := weighted_int hf' n (a/2)
  have hh (v : Velocity) : weighted n (a/2) f v ≤ g v := by
    have hv := mul_pos (half_pos hf.decay) (linearEnergy_pos v)
    refine (mul_le_mul (poly_le hv.le n) (hf.upper v) (hf.density.pos v).le
      (exp_pos _).le).trans_eq ?_
    unfold g bell linearEnergy
    rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
    ring_nf
  exact lt_of_le_of_lt ((integral_mono hw hi hh).trans (le_abs_self _)) (lt_add_of_pos_left _ zero_lt_one)

theorem limit (hf : LogSlice f c C a A L) (hα : 0 < α) (hK : 0 < K)
    (hh : ∀ n, mean (n+2) α f < K) :
    Expected volume (fun v => exp (α * linearEnergy v) * f v) K := by
  let g := fun v => exp (α * linearEnergy v) * f v
  have ht (v : Velocity) : Tendsto (fun n : ℕ => weighted (n+2) α f v) atTop (𝓝 (g v)) :=
    ((poly_limit _).comp (tendsto_add_atTop_nat 2)).mul tendsto_const_nhds
  have hm (n : ℕ) : Measurable (weighted n α f) := by
    unfold weighted
    have hp := (poly_continuous n).measurable
    have he := hf.continuous.measurable
    unfold linearEnergy
    fun_prop
  have hi := lintegral_liminf_le (μ := volume) fun n => (hm (n+2)).ennreal_ofReal
  have hj (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (weighted_int hf (n+2) α)
    (ae_of_all _ fun v => (weighted_pos hf.density hα.le _ v).le)
  have hb : (∫⁻ v, ENNReal.ofReal (g v)) ≤ ENNReal.ofReal K := by
    refine le_trans (le_of_eq (lintegral_congr fun v =>
      (ENNReal.tendsto_ofReal (ht v)).liminf_eq.symm)) (hi.trans ?_)
    refine liminf_le_of_le (h := fun z hz => ?_)
    obtain ⟨n,hn⟩ := hz.exists
    exact hn.trans ((hj n).symm.trans_le (ENNReal.ofReal_le_ofReal (hh n).le))
  have hp : 0 ≤ᵐ[volume] g := ae_of_all _ fun v => (mul_pos (exp_pos _) (hf.density.pos v)).le
  have hg : Measurable g := by
    have h := hf.continuous.measurable
    unfold g linearEnergy
    fun_prop
  have hg' : Integrable g := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hg',(ENNReal.ofReal_le_ofReal_iff hK.le).mp
    ((ofReal_integral_eq_lintegral_ofReal hg' hp).trans_le hb)⟩

/-- A Gaussian moment valid up to every stopping time below `T`. No
Gaussian bounds on any one stopped solution enter the constants. -/
theorem uniform (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : 0 ≤ T) :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
      ∀ t ∈ Icc 0 τ, Expected volume (fun v => exp (α * ‖v‖^2) * u t v) K := by
  obtain ⟨K,hK,h₀⟩ := initial hf
  have hα := half_pos hf.decay
  have hp := penalty_pos b γ (Fisher.cubicCap f) K
  refine ⟨_,cooling_pos hα hp hT,K,hK,?_⟩
  intro τ c C' a' A L' u hτ hi hu t ht
  have hl (n : ℕ) := truncated hu hb hγ hg hd hα (by rwa [hi]) n _ ht
  simp only [hi] at hl
  have he := cooling_pos hα hp ht.1
  have hh := limit (hu.slice _ ht) he hK hl
  have hm := (hu.slice _ ht).continuous.measurable
  have hv := (hu.slice _ ht).density.pos
  refine hh.mono (by fun_prop) (fun v => (mul_pos (exp_pos _) (hv v)).le) (fun v => ?_)
  apply mul_le_mul_of_nonneg_right _ (hv v).le
  exact exp_le_exp.mpr (mul_le_mul (cooling_antitone hα hp ht.1 (ht.2.trans hτ))
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) he.le)

end FengWangKac.Boltzmann.Continuation.Exponential
