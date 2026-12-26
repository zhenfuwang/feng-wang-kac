import FengWangKac.ShortTailEntropy
import FengWangKac.WeakLocalization
import FengWangKac.BranchEntropy

/-!
# Estimates for the unnormalized numerator of the high-energy branch
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortTail

variable {N : ℕ} {L : ℝ} {F : ℝ → Configuration N → ℝ}
  {a : InitialBounds} {g : Velocity → ℝ}

def weight (L : ℝ) : Configuration N → ℝ := 1 - energyCutoff (smoothCutoff L)

def branch (L : ℝ) (G : Configuration N → ℝ) (V : Configuration N) := weight L V * G V

def discarded (L : ℝ) (f : Velocity → ℝ) (n : ℕ) :=
  1 - cutoffMass (N := n) (smoothCutoff L) (tensorDensity f)

theorem weight_range (L : ℝ) (V : Configuration N) : weight L V ∈ Icc 0 1 := by
  have h := smoothCutoff_range L _ (div_nonneg
    ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg N))
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem weight_measurable (L : ℝ) : Measurable (weight (N := N) L) :=
  measurable_const.sub (energyCutoff_smooth L).continuous.measurable

theorem discarded_pos (hn : 0 < N) (hi : InitialDensity a g) : 0 < discarded a.L₀ g N :=
  discardedMass_pos hn (tensorDensity_pos hi.pos) (tensorDensity_mass_one hi.mass) _

theorem branch_mass (hF : IsWeakKacSolution F) (hn : 0 < N) (hi : InitialDensity a g)
    (h₀ : F 0 = tensorDensity g) (t : ℝ) (ht : 0 ≤ t) :
    (∫ V, branch a.L₀ (F t) V) = discarded a.L₀ g N := by
  have he := hF.preservesEnergyLaw ht
  rw [h₀] at he
  have hg := tensorDensity_integrable (N := N)
    (Integrable.of_integral_ne_zero (hi.mass.trans_ne one_ne_zero))
  refine (he.complementary_mass_eq hg (smoothCutoff_measurable _) (smoothCutoff_range _)).trans ?_
  exact (energyCutoff_mass hn (ae_of_all _ (tensorDensity_nonneg hi.nonneg)) hg
    (tensorDensity_mass_one hi.mass) (smoothCutoff_measurable a.L₀)
    (smoothCutoff_range a.L₀) (smoothCutoff_one a.L₀)).1

theorem dominated (hF : IsWeakKacSolution F) (hn : 0 < N) (hi : InitialDensity a g)
    (h₀ : F 0 =ᵐ[volume] tensorDensity g) (t : ℝ) (ht : 0 ≤ t) :
    Dominated a.L₀ (branch a.L₀ (F t)) := by
  filter_upwards [hF.nonneg t ht,weighted_bound hF hn hi h₀ (smoothCutoff a.L₀)
    (smoothCutoff_range _) (smoothCutoff_one _) t ht] with V hv hu
  exact ⟨mul_nonneg (weight_range _ _).1 hv,hu⟩

theorem branch_upper (hF : IsWeakKacSolution F) (hn : 0 < N) (hi : InitialDensity a g)
    (h₀ : F 0 =ᵐ[volume] tensorDensity g) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ V ∂volume, branch a.L₀ (F t) V ≤ tensorDensity (upper a.L₀) V := by
  filter_upwards [hF.product_upper hn hi h₀ t ht,hF.nonneg t ht] with V hu hp
  exact (mul_le_of_le_one_left hp (weight_range _ _).2).trans hu

theorem branch_entropy (hF : IsWeakKacSolution F) (hn : 0 < N) (hi : InitialDensity a g)
    (h₀ : F 0 = tensorDensity g) (t : ℝ) (ht : 0 ≤ t)
    {f : Velocity → ℝ} (hp : EntropyPair (F t) (tensorDensity f))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v, exp (-C * bracket v ^ 5) ≤ f v) :
    discarded a.L₀ g N * normalizedEntropy
      (localizedDensity (weight a.L₀) (F t) (discarded a.L₀ g N)) (tensorDensity f) ≤
      lateConstant a.L₀ C * exp (-2 * (N:ℝ)) := by
  have hq := discarded_pos hn hi
  have he : F 0 =ᵐ[volume] tensorDensity g := Filter.EventuallyEq.of_eq h₀
  refine (dominated hF hn hi he t ht).entropy hn a.gaussian_pos hC hq
    (branch_mass hF hn hi h₀ t ht) (branch_upper hF hn hi he t ht) hf ?_
  exact integrable_entropyDensity_localized hq (weight_measurable _)
    (ae_of_all _ (weight_range _)) (hF.integrable ht) hp.pos hp.integrable

end FengWangKac.ShortTail
