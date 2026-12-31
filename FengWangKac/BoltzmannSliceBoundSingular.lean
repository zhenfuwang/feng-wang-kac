import FengWangKac.BoltzmannSliceBoundTests

/-! # Each positive singular time is detected by its velocity slice alone -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

open LocalMass LocalMass.Kato LocalMass.Kato.InteriorTrace

theorem nonpersistent (S : Scheme b γ f) (φ : ℕ → ℕ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (T : ℝ) :
    ¬ Persistent (S.path ∘ φ) T := by
  intro h
  obtain ⟨α,k,H⟩ := Partial.Balance.make S.soft hc he
  obtain ⟨s,hs,hi⟩ := h.interval
  exact (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hs.2)).ne'
    (measure_mono_null hi (scheme_null H hb S φ))

theorem admissible (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ n : ℕ, Admissible (-(γ+ν₀)) ν₀ n :=
  admissible_exists ⟨by linarith,by linarith [S.soft.1,hb.exponent.1]⟩
    ⟨hb.exponent.1,by linarith [S.soft.1]⟩

/-- The essential bound is required only on the single slice at T. -/
theorem regular_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    T ∈ Smoothing.smoothTimes u ↔ FiniteHeight (u T) := by
  obtain ⟨α,k,H⟩ := Partial.Balance.make S.soft hc he
  obtain ⟨n,hn⟩ := admissible S hb hc
  rw [finite_height_iff hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht
    (nonpersistent S φ hb hc he T),Smoothing.smoothTimes,singular_eq H hb hl]
  simp [ht]

theorem singular_eq_height (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    singular u = {t | 0 < t ∧ ¬ FiniteHeight (u t)} := by
  ext t
  by_cases ht : 0 < t
  · rw [mem_setOf,← regular_iff hl hb hc he ht,Smoothing.smoothTimes]
    simp [ht]
  exact iff_of_false (fun h => ht h.1) (fun h => ht h.1)

theorem singular_eq_power (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    singular u = {t | 0 < t ∧ ∀ m > -(γ+ν₀), ∀ K, ¬ CapMass.Growth (u t) 0 K m} := by
  obtain ⟨n,hn⟩ := admissible S hb hc
  rw [singular_eq_height hl hb hc he]
  ext t
  simp only [mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [height_power hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht
    (nonpersistent S φ hb hc he t)]
  simp

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
