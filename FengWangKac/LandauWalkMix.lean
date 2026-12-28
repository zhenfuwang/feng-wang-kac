import FengWangKac.LandauWalkMeanJet

/-! # Uniform choice among the three rotation fields -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}

def mix (F : Fin 3 → Velocity → ℝ) (x : Velocity) :=
  (3:ℝ)⁻¹ * ∑ i, F i x

variable {F₀ : Fin 3 → Velocity → ℝ}

theorem mix_smooth (hf : ∀ i, ContDiff ℝ ∞ (F₀ i)) : ContDiff ℝ ∞ (mix F₀) :=
  contDiff_const.mul (ContDiff.sum fun i _ => hf i)

theorem mix_interval (hb : ∀ i, F₀ i x ∈ Icc A B) : mix F₀ x ∈ Icc A B := by
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hl hu
  unfold mix
  constructor <;> linarith

theorem sum_bundle (hf : ∀ i, ContDiff ℝ ∞ (F₀ i)) (n : ℕ) (x : Velocity) :
    bundle n (fun y => ∑ i, F₀ i y) x = ∑ i, bundle n (F₀ i) x := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [add_bundle (hf _) ((hf _).add (hf _)),add_bundle (hf _) (hf _)]

theorem mix_bound (hf : ∀ i, ContDiff ℝ ∞ (F₀ i)) (hb : ∀ i, ‖bundle n (F₀ i) x‖ ≤ M) :
    ‖bundle n (mix F₀) x‖ ≤ M := by
  have he : bundle n (mix F₀) x = (3:ℝ)⁻¹ • ∑ i, bundle n (F₀ i) x :=
    (scale_bundle (ContDiff.sum (s := Finset.univ) fun i _ => hf i) _ n x).trans
      (congrArg ((3:ℝ)⁻¹ • ·) (sum_bundle hf n x))
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹)]
  have h := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun i _ => hb i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

end Walk

end Landau

end FengWangKac
