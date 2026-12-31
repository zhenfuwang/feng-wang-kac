import FengWangKac.BoltzmannHSUbcInit

/-! # Splitting time by the integrated transfer rate -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

theorem segment_add (hi : IntegrableOn Z (Ioc s t)) (hr : a ∈ Icc s t) :
    (∫ r in Ioc s t, Z r) = (∫ r in Ioc s a, Z r) + ∫ r in Ioc a t, Z r := by
  have h₁ := hi.mono_set (Ioc_subset_Ioc_right hr.2)
  have h₂ := hi.mono_set (Ioc_subset_Ioc_left hr.1)
  have hd : Disjoint (Ioc s a) (Ioc a t) :=
    Set.disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1)
  rw [← Ioc_union_Ioc_eq_Ioc hr.1 hr.2]
  exact setIntegral_union hd measurableSet_Ioc h₁ h₂

theorem budget_split (hi : IntegrableOn Z (Ioc s t)) (ht : s ≤ t)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hh : (∫ r in Ioc s t, Z r) ≤ C+D) :
    ∃ a ∈ Icc s t, (∫ r in Ioc s a, Z r) ≤ C ∧ (∫ r in Ioc a t, Z r) ≤ D := by
  by_cases h : (∫ r in Ioc s t, Z r) ≤ C
  · exact ⟨t,⟨ht,le_rfl⟩,h,by simpa using hd⟩
  have hx : ContinuousOn (fun a => ∫ r in Ioc s a, Z r) (Icc s t) :=
    intervalIntegral.continuousOn_primitive
      ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ht hx
    (show C ∈ Icc (∫ r in Ioc s s, Z r) (∫ r in Ioc s t, Z r) from
      ⟨by simpa using hc,le_of_not_ge h⟩)
  dsimp only at he
  refine ⟨a,ha,he.le,?_⟩
  rw [segment_add hi ha,he] at hh
  exact le_of_add_le_add_left hh

theorem segment_mono (hi : IntegrableOn Z (Ioc s t))
    (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ Z r)
    (ha : Ioc a A ⊆ Ioc s t) :
    (∫ r in Ioc a A, Z r) ≤ ∫ r in Ioc s t, Z r :=
  setIntegral_mono_set hi hp (ae_of_all _ fun _ => @ha _)

theorem segment_product (hi : IntegrableOn B₂ (Ioc s t))
    (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ B₂ r)
    (hj : IntegrableOn (fun r => B₂ r * Z r) (Ioc s t))
    (hz : ∀ r ∈ Ioc s t, Z r ≤ C) :
    (∫ r in Ioc s t, B₂ r * Z r) ≤ (∫ r in Ioc s t, B₂ r) * C := by
  rw [← integral_mul_const]
  refine integral_mono_ae hj (hi.mul_const C) ?_
  filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with r hr hr'
  exact mul_le_mul_of_nonneg_left (hz r hr') hr

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
