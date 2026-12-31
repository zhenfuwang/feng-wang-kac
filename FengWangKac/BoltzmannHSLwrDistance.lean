import FengWangKac.BoltzmannHSLwrBlock

/-! # Weighted total variation controlled by ordinary variation and fourth moments -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Sums

def weight2 (V : Configuration n) := 1 + ∑ i, ‖V i‖^2

def variation2 (F G : Configuration n → ℝ) := ∫ V, weight2 V * |F V - G V|

theorem weight2_nonneg (V : Configuration n) : 0 ≤ weight2 V := by
  unfold weight2
  positivity

theorem weight2_continuous : Continuous (weight2 (n := n)) := by
  unfold weight2
  fun_prop

theorem weight2_bound (hδ : 0 < δ) (V : Configuration n) :
    weight2 V ≤ (1+n*δ⁻¹) + δ * quartic V := by
  have h (i : Fin n) : ‖V i‖^2 ≤ δ⁻¹ + δ*‖V i‖^4 := by
    rw [← sub_le_iff_le_add,← one_div,le_div_iff₀ hδ]
    linarith [sq_nonneg (δ*‖V i‖^2-1/2)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hh
  unfold weight2 quartic
  linarith

theorem weighted_test_int (hf : FisherLaw F I)
    (he : Integrable (fun V => quartic V * F V)) (hh : Measurable H)
    (hm : ∀ V, ‖H V‖ ≤ K*weight2 V) :
    Integrable (fun V => H V * F V) := by
  refine (((hf.integrable.const_mul (1+n*(1:ℝ)⁻¹)).add he).const_mul K).mono'
    (hh.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
  filter_upwards [hf.nonneg] with V hV
  rw [norm_mul,Real.norm_of_nonneg hV]
  have hk : 0 ≤ K := by
    have h₀ := (norm_nonneg _).trans (hm (0 : Configuration n))
    simpa [weight2] using h₀
  have h := weight2_bound one_pos V
  rw [one_mul] at h
  refine (mul_le_mul_of_nonneg_right ((hm V).trans (mul_le_mul_of_nonneg_left h hk)) hV).trans_eq ?_
  simp only [Pi.add_apply]
  ring

theorem variation2_bound (hf : FisherLaw F I) (hg : FisherLaw G I)
    (he : Expected volume (fun V => quartic V * F V) M)
    (he' : Expected volume (fun V => quartic V * G V) M) (hδ : 0 < δ) :
    Expected volume (fun V => weight2 V * |F V - G V|)
      ((1+n*δ⁻¹)*variation F G + δ*(M+M)) := by
  have hd : Expected volume (fun V => |F V - G V|) (variation F G) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hx := (hd.scale (show 0 ≤ 1+n*δ⁻¹ by positivity)).add ((he.add he').scale hδ.le)
  have hm := weight2_continuous.aestronglyMeasurable.mul hd.integrable.aestronglyMeasurable
  have hh : ∀ᵐ V ∂volume, ‖weight2 V * |F V - G V|‖ ≤
      (1+n*δ⁻¹)*|F V-G V| + δ*(quartic V * F V + quartic V * G V) := by
    filter_upwards [hf.nonneg,hg.nonneg] with V hV hW
    rw [Real.norm_of_nonneg (mul_nonneg (weight2_nonneg _) (abs_nonneg _))]
    refine (mul_le_mul_of_nonneg_right (weight2_bound hδ V) (abs_nonneg _)).trans ?_
    rw [add_mul,mul_assoc δ,← mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (quartic_nonneg V)) hδ.le)
    simpa [abs_of_nonneg hV,abs_of_nonneg hW] using (abs_sub_le (F V) 0 (G V))
  exact ⟨hx.integrable.mono' hm hh,
    (le_abs_self _).trans ((norm_integral_le_of_norm_le hx.integrable hh).trans hx.le)⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
