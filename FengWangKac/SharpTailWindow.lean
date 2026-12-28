import FengWangKac.SharpTailFisherLimit

/-!
# Gaussian barriers for the polynomial Fisher approximation
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff

namespace FengWangKac.Sharp
open KacFisherPropagation

variable {N : ℕ} {l L U H : ℝ} {f : Velocity → ℝ} {F : ℝ → Configuration N → ℝ}

theorem tensor_window (N : ℕ) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hcont : Continuous f) :
    ∃ W R : RadialWeight N, Window (tensorDensity f) W R := by
  let D := envelopeCost l L
  let c := min l 1
  let C := exp (D * N)
  let d := (1:ℝ)
  have hd : 0 < d := zero_lt_one
  have hC : 0 < C := exp_pos _
  have hc : 0 < c := lt_min hl zero_lt_one
  have hD : 0 < D := zero_lt_one.trans (envelopeCost_gt_one l hL)
  have hi := Integrable.of_integral_ne_zero (particle_gaussian_mass_pos (N := N) hd hD).ne'
  have hj := Integrable.of_integral_ne_zero (particle_gaussian_mass_pos (N := N) hC hc).ne'
  have hb (V : Configuration N) : d * exp (-D * energy V) ≤ tensorDensity f V ∧
      tensorDensity f V ≤ C * exp (-c * energy V) := by
    simpa only [C,D,c,d,one_mul,sub_eq_add_neg,exp_add,neg_mul] using
      tensor_envelope_bounds hl hL hf hcont V
  let W : RadialWeight N := ⟨fun x => C * exp (-c*x),by fun_prop,
    fun x _ => mul_pos hC (exp_pos _),hj⟩
  let R : RadialWeight N := ⟨fun x => C * exp (-c*x) + d * exp (-D*x) / 2,by fun_prop,
    fun x _ => add_pos (mul_pos hC (exp_pos _)) (half_pos (mul_pos hd (exp_pos _))),
    hj.add (hi.div_const _)⟩
  have he (V) : R.density V = W.density V + d * exp (-D * energy V) / 2 := rfl
  refine ⟨W,R,fun V => ?_,fun V => ?_,fun V => (hb V).2,
    3*C,by positivity,c,hc,D,hD,d/2,half_pos hd,fun V => ?_⟩
  · rw [he]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [he,add_sub_cancel_left,mul_div_cancel₀ _ (by norm_num)]
    exact (hb V).1
  · rw [he,add_sub_cancel_left]
    change _ ∧ C * exp (-c * energy V) + _ + C * exp (-c * energy V) ≤ _
    constructor
    · exact le_of_eq (by ring)
    · linarith only [(hb V).1,(hb V).2,mul_pos hC (exp_pos (-c * energy V))]

theorem tensor_fisher_propagation_of_gradient (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖logGradient f v‖ ≤ U * bracket v) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    ∀ t, 0 ≤ t → ParticleFisherBound (F t)
      (√((∫ V : Configuration N, totalCost (tensorDensity f) V) / N)) := by
  letI : NeZero N := ⟨hn.ne'⟩
  have ht := tensor_regular (N := N) hc
  have hp := tensorDensity_pos (N := N) hf.pos
  choose Q hQ using fun r : ℕ => refinement_exists hn (lowEnergy_isCompact r N)
    ht hp (fun σ V => tensorDensity_permute f V σ)
  let P := fun j : Level => Q j.1 j.2.1 j.2.2
  have p : Orbit (tensorDensity f) P := hQ
  obtain ⟨W,R,w⟩ := tensor_window N hl hL hf hc.continuous
  obtain ⟨G,hG,h₁,e,hb'⟩ := w.weak_limit p ht.continuous (tensorDensity_mass_one hf.mass)
  obtain ⟨C,hC,c,hc',D,hD,d,hd,he⟩ := w.gaussian
  have hg : KacEnvelope G := by
    refine ⟨C,hC,c,hc',D,hD,d,hd,?_⟩
    intro t _
    filter_upwards [hb' t] with V h
    constructor <;> linarith only [(he V).1,(he V).2,(abs_le.mp h).1,(abs_le.mp h).2]
  have eq := unique_of_reciprocal_contraction (fun _ h => h.reciprocal_contraction hn)
    hF hG hg.energy_bounded (h₀.trans h₁.symm)
  exact endpoint_fisher (e.congr (fun t h => (eq t h).symm)) p ht hp
    (tensor_fisher_cost_of_gradient hl hL hf hc hb hn)

theorem tensor_fisher_propagation (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f U H) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    ∀ t, 0 ≤ t → ParticleFisherBound (F t)
      (√((∫ V : Configuration N, totalCost (tensorDensity f) V) / N)) :=
  tensor_fisher_propagation_of_gradient hl hL hf hc hb.gradient hn hF h₀

end FengWangKac.Sharp
