import FengWangKac.BoltzmannHSEawSpatial

/-! # Power comparison calculus for the varying probe parameters -/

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

def Power (F : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r > (0:ℝ), F r = C*r^α

def LowerOrder (F : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), F r ≤ ε*r^α

namespace Power

theorem const (C : ℝ) : Power (fun _ => C) 0 :=
  ⟨C,by simp⟩

theorem linear : Power (fun r => r) 1 :=
  ⟨1,by simp⟩

theorem base (α : ℝ) : Power (fun r => r^α) α :=
  ⟨1,by simp⟩

theorem nested (α δ : ℝ) : Power (fun r => (r^α)^δ) (α*δ) :=
  ⟨1,fun r hr => by dsimp only; rw [Real.rpow_mul hr.le,one_mul]⟩

theorem root : Power (fun r => √r) (1/2) :=
  ⟨1,fun r _ => by dsimp only; rw [Real.sqrt_eq_rpow,one_mul]⟩

theorem mul (hf : Power Q α) (hg : Power Y₀ δ) :
    Power (fun r => Q r * Y₀ r) (α+δ) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C*D, fun r hr => by dsimp only; rw [hC r hr,hD r hr,Real.rpow_add hr]; ring⟩

theorem div (hf : Power Q α) (hg : Power Y₀ δ) :
    Power (fun r => Q r / Y₀ r) (α-δ) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C/D, fun r hr => by dsimp only; rw [hC r hr,hD r hr,Real.rpow_sub hr]; ring⟩

theorem pow (hf : Power Q α) (n : ℕ) :
    Power (fun r => Q r ^ n) (α*n) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C^n, fun r hr => by dsimp only; rw [hC r hr,mul_pow,Real.rpow_mul_natCast hr.le]⟩

theorem small (hf : Power Q α) (h : δ < α) : LowerOrder Q δ := by
  obtain ⟨C,hC⟩ := hf
  intro ε hε
  filter_upwards [small_cost (sub_pos.mpr h) hε C,self_mem_nhdsWithin] with r hs hr
  have hr' := mem_Ioi.mp hr
  rw [Real.rpow_sub hr',← mul_div_assoc,div_le_iff₀ (by positivity)] at hs
  rwa [hC _ hr']

end Power

theorem LowerOrder.add (hf : LowerOrder Q α) (hg : LowerOrder Y₀ α) :
    LowerOrder (fun r => Q r + Y₀ r) α := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with r hr hs
  linarith

theorem LowerOrder.unit (hf : LowerOrder Q α) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Q r ≤ r^α := by
  simpa only [one_mul] using hf _ zero_lt_one

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
