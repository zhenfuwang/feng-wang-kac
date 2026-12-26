import FengWangKac.KacProbability
import FengWangKac.KacRadialSandwich

/-!
# Existence and Gaussian comparison at the product datum

We construct a probability solution using two fixed stationary radial
envelopes. Uniqueness at this single datum transfers the estimates to
any given weak solution of the master equation with the same initial law.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}

theorem weak_solution_between_radial {p q : ℝ → ℝ} {g : Configuration N → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hi : Integrable (p ∘ energy (N := N))) (hj : Integrable (q ∘ energy (N := N)))
    (hpos : ∀ x, 0 ≤ x → 0 < p x) (hlt : ∀ x, 0 ≤ x → p x < q x)
    (hg : Continuous g) (hm : (∫ V, g V) = 1)
    (hb : ∀ V, p (energy V) ≤ g V ∧ g V ≤ q (energy V)) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = g ∧
      ∀ t, ∀ᵐ V ∂volume, p (energy V) ≤ F t V ∧ F t V ≤ q (energy V) := by
  let W : RadialWeight N := ⟨fun x => (q x - p x) / 2,(hq.sub hp).div_const _,
    fun x hx => half_pos (sub_pos.mpr (hlt x hx)),(hj.sub hi).div_const _⟩
  let R : RadialWeight N := ⟨fun x => (q x + p x) / 2,(hq.add hp).div_const _,
    fun x hx => half_pos (add_pos ((hpos x hx).trans (hlt x hx)) (hpos x hx)),
      (hj.add hi).div_const _⟩
  let u := fun V => (g V - R.density V) / W.density V
  have hW : Continuous W.density := (W.smooth.comp contDiff_energy).continuous
  have hR : Continuous R.density := (R.smooth.comp contDiff_energy).continuous
  have hu : Continuous u := (hg.sub hR).div hW (fun V => (W.pos V).ne')
  have he (V) : R.density V - W.density V = p (energy V) ∧
      R.density V + W.density V = q (energy V) := by
    change (q _ + p _) / 2 - (q _ - p _) / 2 = _ ∧ (q _ + p _) / 2 + (q _ - p _) / 2 = _
    constructor <;> ring
  have ho (V) : W.density V ≤ R.density V := by
    have he' := (Nat.cast_nonneg N).trans (energy_ge_count V)
    linarith only [(he V).1,hpos _ he']
  have h₀ : (fun V => R.density V + u V * W.density V) = g := by
    funext V
    simp [u,(W.pos V).ne']
  have hu' : ∀ᵐ V ∂W.law, |u V| ≤ 1 := by
    filter_upwards with V
    unfold u
    rw [abs_div,abs_of_pos (W.pos V),div_le_iff₀ (W.pos V),one_mul,abs_le]
    constructor <;> linarith only [(he V).1,(he V).2,(hb V).1,(hb V).2]
  obtain ⟨F,hF,hi₀,hb'⟩ := W.probability_solution R hu.aestronglyMeasurable hu' ho
    (by rw [h₀,hm])
  refine ⟨F,hF,hi₀.trans h₀,fun t => ?_⟩
  filter_upwards [hb' t] with V h
  rw [abs_le] at h
  constructor <;> linarith only [h.1,h.2,(he V).1,(he V).2]

/-- Product initial data admit a weak solution for every particle count. -/
theorem InitialDensity.exists_bounded_kac (hf : InitialDensity a f) (N : ℕ) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity f ∧
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
        ∀ t, 0 ≤ t → ∀ᵐ V ∂volume,
          d * exp (-D * FengWangKac.energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * FengWangKac.energy V) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,ho,hb,hi,hj⟩ := hf.integrable_radial_sandwich N
  have hg : Continuous (tensorDensity (N := N) f) := by
    unfold tensorDensity
    exact continuous_finset_prod _ fun i _ => hf.continuous.comp (continuous_apply i)
  obtain ⟨F,hF,h₀,he⟩ := weak_solution_between_radial
    (p := fun x => d * exp (-D * x)) (q := fun x => C * exp (-c * x))
    (by fun_prop) (by fun_prop) hi hj (fun x _ => mul_pos hd (exp_pos _)) ho hg
    (tensorDensity_mass_one hf.mass) hb
  exact ⟨F,hF,h₀,C,hC,c,hc,D,hD,d,hd,fun t _ => he t⟩

end FengWangKac
