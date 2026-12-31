import FengWangKac.BoltzmannMassTimeGlobal

/-! # Summing a truncated geometric profile -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def profile (X Y V : ℝ) (n : ℕ) := min (X^n) (V*Y^n)

def cost (X Y : ℝ) := X/(X-1) + 1/(1-Y)

theorem cost_pos (hx : 1 < X) (hy : Y < 1) : 0 < cost X Y :=
  add_pos (div_pos (one_pos.trans hx) (sub_pos.mpr hx))
    (div_pos one_pos (sub_pos.mpr hy))

theorem partial_sum (hx : 1 < X) (Y V : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, profile X Y V i ≤ X^n/(X-1) := by
  refine (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => show profile X Y V i ≤ X^i from min_le_left _ _)).trans ?_
  rw [geom_sum_eq hx.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hx).le

theorem sum_aux (hx : 1 < X) (hy : Y ∈ Ico (0:ℝ) 1)
    (hw : 0 ≤ W) (h : ∀ n, profile X Y V n ≤ W) (n : ℕ) :
    (∑ i ∈ Finset.range n, profile X Y V i) + min W (V*Y^n)/(1-Y) ≤ cost X Y * W := by
  have hX := one_pos.trans hx
  have hd := sub_pos.mpr hx
  have he := sub_pos.mpr hy.2
  have eq : cost X Y * W = X/(X-1)*W+W/(1-Y) := by unfold cost; ring
  induction n with
  | zero =>
    rw [Finset.sum_range_zero,zero_add,eq]
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_right (min_le_left _ _) he.le)
  | succ n ih =>
    rcases le_or_gt (V*Y^n) W with hn|hn
    · rw [Finset.sum_range_succ]
      rw [min_eq_right hn] at ih
      refine le_trans (b := (∑ i ∈ Finset.range n, profile X Y V i) + V*Y^n +
        (V*Y^(n+1))/(1-Y)) (add_le_add (add_le_add le_rfl (min_le_right _ _))
          (div_le_div_of_nonneg_right (min_le_right _ _) he.le)) ?_
      rw [add_assoc,show V*Y^n + V*Y^(n+1)/(1-Y) = V*Y^n/(1-Y) by
        rw [pow_succ]; field_simp; ring]
      exact ih
    have ha := (min_le_iff.mp (h n)).resolve_right hn.not_ge
    rw [eq]
    refine add_le_add ((partial_sum hx _ _ _).trans ?_)
      (div_le_div_of_nonneg_right (min_le_left _ _) he.le)
    rw [pow_succ,div_mul_eq_mul_div,mul_comm (X^n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hX.le) hd.le

theorem sum_bound (hx : 1 < X) (hy : Y ∈ Ico (0:ℝ) 1)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (h : ∀ n, profile X Y V n ≤ W) (n : ℕ) :
    (∑ i ∈ Finset.range n, profile X Y V i) ≤ cost X Y * min W (X^n) := by
  have hY := hy.1
  have hX := one_pos.trans hx
  have hd := sub_pos.mpr hx
  have he := sub_pos.mpr hy.2
  rcases le_total W (X^n) with h'|h'
  · rw [min_eq_left h']
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg (le_min hw (by positivity)) he.le)) (sum_aux hx hy hw h n)
  rw [min_eq_right h',cost,add_mul]
  refine (partial_sum hx Y V n).trans (le_add_of_le_of_nonneg ?_ (by positivity))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hx.le) hd.le

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
