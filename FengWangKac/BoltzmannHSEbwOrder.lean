import FengWangKac.BoltzmannHSEbvDrift

/-! # A finite power calculus for the contact budget -/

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
def Order (Q : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, |Q r| ≤ C*r^α

namespace Order

theorem of_power (h : Power Q α) : Order Q α := by
  obtain ⟨C,hC⟩ := h
  refine ⟨|C|,abs_nonneg _,fun r hr => ?_⟩
  rw [hC r hr.1,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]

theorem const (C : ℝ) : Order (fun _ => C) 0 := of_power (Power.const C)

theorem linear : Order (fun r => r) 1 := of_power Power.linear

theorem base (C : ℝ) : Order (fun r => r^C) C := of_power (Power.base C)

theorem root : Order (fun r => √r) (1/2) := of_power Power.root

theorem nat (n : ℕ) : Order (fun r => r^n) n := by
  simpa only [Real.rpow_natCast] using base n

theorem relax (h : Order Q α) (hδ : δ ≤ α) : Order Q δ := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,fun r hr => (he r hr).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hδ) hC)⟩

theorem add (h : Order Q α) (h' : Order Y₀ α) : Order (fun r => Q r + Y₀ r) α := by
  obtain ⟨C,hC,h₁⟩ := h
  obtain ⟨D,hD,h₂⟩ := h'
  exact ⟨C+D,add_nonneg hC hD,fun r hr => (abs_add_le _ _).trans
    ((add_le_add (h₁ r hr) (h₂ r hr)).trans_eq (add_mul _ _ _).symm)⟩

theorem mul (h : Order Q α) (h' : Order Y₀ δ) :
    Order (fun r => Q r * Y₀ r) (α+δ) := by
  obtain ⟨C,hC,h₁⟩ := h
  obtain ⟨D,hD,h₂⟩ := h'
  refine ⟨C*D,mul_nonneg hC hD,fun r hr => ?_⟩
  rw [abs_mul,Real.rpow_add hr.1]
  exact (mul_le_mul (h₁ r hr) (h₂ r hr) (abs_nonneg _)
    (mul_nonneg hC (Real.rpow_nonneg hr.1.le _))).trans_eq (by ring)

theorem left (h : Order Q α) (D : ℝ) : Order (fun r => D*Q r) α := by
  simpa only [zero_add] using (const D).mul h

theorem right (h : Order Q α) (D : ℝ) : Order (fun r => Q r*D) α := by
  simpa only [add_zero] using h.mul (const D)

theorem absolute (h : Order Q α) : Order (fun r => |Q r|) α := by simpa only [Order,abs_abs]

theorem small (h : Order Q α) (hδ : δ < α) : LowerOrder Q δ := by
  obtain ⟨C,_,hh⟩ := h
  intro ε hε
  have hi := (show Power (fun r => C*r^α) α from ⟨C,fun _ _ => rfl⟩).small hδ
  filter_upwards [hi ε hε,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0:ℝ) < 1))]
    with r h hr hu
  exact (le_abs_self _).trans ((hh r ⟨hr,hu⟩).trans h)

end Order

theorem power_nested (h : Power Q α) (hQ : 0 ≤ Q 1) (δ : ℝ) :
    Power (fun r => (Q r)^δ) (α*δ) := by
  obtain ⟨C,hC⟩ := h
  rw [hC 1 zero_lt_one,Real.one_rpow,mul_one] at hQ
  refine ⟨C^δ,fun r hr => ?_⟩
  dsimp only
  rw [hC r hr,Real.mul_rpow hQ (Real.rpow_nonneg hr.le _),Real.rpow_mul hr.le]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
