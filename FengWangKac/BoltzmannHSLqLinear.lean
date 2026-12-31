import FengWangKac.BoltzmannHSLqVector

/-! # Transport and linear combinations of weakly convergent vector fields -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Weak

theorem add (h : Weak μ 𝒰 Vs V) (g : Weak μ 𝒰 Ws W) :
    Weak μ 𝒰 (fun n => Vs n + Ws n) (V+W) := by
  refine ⟨fun n => (h.mem n).add (g.mem n),h.limit.add g.limit,?_,?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := g.bound
    refine ⟨C+D,fun n => ?_⟩
    rw [vec_add (h.mem n) (g.mem n)]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  intro y
  simp_rw [fun n => vec_add (h.mem n) (g.mem n),vec_add h.limit g.limit,inner_add_left]
  exact (h.tends y).add (g.tends y)

theorem sub (h : Weak μ 𝒰 Vs V) (g : Weak μ 𝒰 Ws W) :
    Weak μ 𝒰 (fun n => Vs n - Ws n) (V-W) := by
  refine ⟨fun n => (h.mem n).sub (g.mem n),h.limit.sub g.limit,?_,?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := g.bound
    refine ⟨C+D,fun n => ?_⟩
    rw [vec_sub (h.mem n) (g.mem n)]
    exact (norm_sub_le _ _).trans (add_le_add (hC n) (hD n))
  intro y
  simp_rw [fun n => vec_sub (h.mem n) (g.mem n),vec_sub h.limit g.limit,inner_sub_left]
  exact (h.tends y).sub (g.tends y)

theorem linear (h : Weak μ 𝒰 Vs V)
    (A : (Ω → Velocity) → (Ω' → Velocity)) (L : Field μ →L[ℝ] Field μ')
    (ha : ∀ W, MemLp W 2 μ → MemLp (A W) 2 μ')
    (he : ∀ W, MemLp W 2 μ → vec μ' (A W) = L (vec μ W)) :
    Weak μ' 𝒰 (fun n => A (Vs n)) (A V) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun n => ha _ (h.mem n),ha _ h.limit,⟨‖L‖*C,fun n => ?_⟩,?_⟩
  · rw [he _ (h.mem n)]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg L))
  simp_rw [fun n => he _ (h.mem n),he _ h.limit]
  exact h.tends.linear L

theorem preserving (h : Weak μ 𝒰 Vs V) {T : Ω' → Ω} (ht : MeasurePreserving T μ' μ) :
    Weak μ' 𝒰 (fun n => Vs n ∘ T) (V ∘ T) := by
  refine h.linear (fun W => W ∘ T)
    (Lp.compMeasurePreservingₗᵢ (E := Velocity) (p := 2) ℝ T ht).toContinuousLinearMap
    (fun _ hw => hw.comp_measurePreserving ht) ?_
  intro W hw
  rw [vec_eq (hw.comp_measurePreserving ht),vec_eq hw]
  rfl

end Weak

end Continuation.Viscosity
end FengWangKac.Boltzmann
