import FengWangKac.BoltzmannHSEcbAbsolute

/-! # Scale-invariant compact bound for the signed flux probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem segment_order (hν : ν₀ < 1/2) (hd : δ ≤ 1/2)
    (G D A L M : ℝ) :
    Order (fun r => segment ν₀ G D A L r M δ) (3+δ) := by
  have hq := (Order.nat 3).left (quota M)
  have h₁ := ((Order.base (3-2-ν₀)).left
    (invCost (quota M) 3 (1+2*ν₀)*(17*L)^(3-(1+2*ν₀)))).left (near_cost L G)
  have h₂ := ((hq.left (freezingCost A G)).mul (Order.base δ)).right
    (allowance M (2+ν₀+δ))
  have h₃ := (((((Order.nat 3).left (measureCost*M)).right (D/(δ-ν₀))).right
    (A^(δ-ν₀))).mul (Order.base δ)).right (allowance M (2+ν₀))
  exact ((h₁.mul hq).relax (by push_cast; linarith)).add
    ((h₂.relax (by push_cast; linarith)).add (h₃.relax (by push_cast; linarith)))

theorem compact_order (hd : δ ≤ 1/2) (ν₀ G D L A M κ : ℝ) :
    Order (fun r => compactAllowance ν₀ G D L A M δ δ κ r) (3+δ) := by
  have h₁ := ((Order.base δ).right (allowance M (2+ν₀+δ))).left (deltaCost G D L)
  have h₂ := (Order.base δ).right (allowance M (2+ν₀))
  have h₃ := ((Order.base δ).left (M/κ)).right (allowance M (2+ν₀))
  have h₄ := (Order.linear.right M).relax (show δ ≤ 1 by linarith)
  have hh := ((Order.nat 3).left (64*bulk*M)).right ((A/2)^(-ν₀))
  exact (hh.mul (h₁.add ((h₂.add (h₃.add h₄)).left G))).relax (by push_cast; linarith)

theorem remote_order (hν : 0 < ν₀) (hd : δ ≤ 1/2) (G B M : ℝ) :
    Order (fun r => remoteAllowance ν₀ G r B M) (3+δ) := by
  have h₁ := (Order.base ν₀).mul ((Order.nat 2).left (slabCost G 1))
  have h₂ := Order.root.add (((Order.root.left 16).left B).left 16)
  have h₃ := (((Order.linear.left 16).left B).left 16).relax
    (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₄ := Order.linear.right M
  exact (h₁.mul ((h₂.mul h₄).add (h₃.mul h₄))).relax (by push_cast; linarith)

theorem total_order (hν : ν₀ ∈ Ioo (0:ℝ) (1/2)) (hd : δ ≤ 1/2)
    (G D B M κ A L : ℝ) :
    Order (fun r => total ν₀ G D B M δ κ A L r) (3+δ) :=
  (segment_order hν.2 hd _ _ _ _ _).add
    ((compact_order hd _ _ _ _ _ _ _).add (remote_order hν.1 hd _ _ _))

def radius : ℝ := (2048:ℝ)⁻¹ ^ 2

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem fixed_separation (hr : r ∈ Ioc 0 radius) : Separation 1 4 64 r := by
  have ht := hr.1
  have hu := hr.2
  unfold radius at hu
  refine ⟨le_rfl,by norm_num,by norm_num,?_,Real.sqrt_le_one.mpr (by linarith),ht⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ht.le]
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
