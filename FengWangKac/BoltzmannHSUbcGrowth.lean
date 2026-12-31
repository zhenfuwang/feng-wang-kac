import FengWangKac.BoltzmannHSUbcPieces

/-! # A measurable integral Gronwall estimate by rate budgets -/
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

structure Subsolution (B Z : ℝ → ℝ) (C s t : ℝ) : Prop where
  rate : IntegrableOn B (Ioc s t)
  pos : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ B r
  weight : IntegrableOn (fun r => B r * Z r) (Ioc s t)
  nonneg : ∀ r ∈ Icc s t, 0 ≤ Z r
  estimate : ∀ a ∈ Icc s t, Z a ≤ C + ∫ r in Ioc s a, B r * Z r

theorem Subsolution.restrict (h : Subsolution B₂ Z C s t) (ha : a ≤ t) :
    Subsolution B₂ Z C s a := by
  have hy : Ioc s a ⊆ Ioc s t := Ioc_subset_Ioc_right ha
  exact ⟨h.rate.mono_set hy,ae_restrict_of_ae_restrict_of_subset hy h.pos,
    h.weight.mono_set hy,fun _ hr => h.nonneg _ (Icc_subset_Icc_right ha hr),
    fun _ hr => h.estimate _ (Icc_subset_Icc_right ha hr)⟩

theorem Subsolution.upper (h : Subsolution B₂ Z C s t) (ha : a ∈ Icc s t) :
    Z a ≤ C + ∫ r in Ioc s t, B₂ r * Z r := by
  refine (h.estimate a ha).trans (add_le_add_left (segment_mono h.weight ?_
    (Ioc_subset_Ioc_right ha.2)) C)
  filter_upwards [h.pos,ae_restrict_mem measurableSet_Ioc] with r hr hr'
  exact mul_nonneg hr (h.nonneg r (Ioc_subset_Icc_self hr'))

theorem Subsolution.increment (h : Subsolution B₂ Z C s t) (ha : a ∈ Icc s t)
    (hb : (∫ r in Ioc a t, B₂ r) ≤ x) :
    (∫ r in Ioc a t, B₂ r * Z r) ≤ x * (C + ∫ r in Ioc s t, B₂ r * Z r) := by
  have hy : Ioc a t ⊆ Ioc s t := Ioc_subset_Ioc_left ha.1
  have hn := (h.nonneg a ha).trans (h.upper ha)
  exact (segment_product (h.rate.mono_set hy) (ae_restrict_of_ae_restrict_of_subset hy h.pos)
    (h.weight.mono_set hy) (fun _ hr => h.upper (Ioc_subset_Icc_self (hy hr)))).trans
      (mul_le_mul_of_nonneg_right hb hn)

theorem Subsolution.growth (h : Subsolution B₂ Z C s t) (ht : s ≤ t)
    (n : ℕ) (hb : (∫ r in Ioc s t, B₂ r) ≤ (n:ℝ)/2) :
    C + (∫ r in Ioc s t, B₂ r * Z r) ≤ 2^n * C := by
  induction n generalizing t with
  | zero =>
    have he := h.increment (a := s) ⟨le_rfl,ht⟩ hb
    simp only [Nat.cast_zero,zero_div,zero_mul] at he
    simpa using he
  | succ n ih =>
    rw [Nat.cast_succ,add_div] at hb
    obtain ⟨a,ha,h₁,h₂⟩ := budget_split h.rate ht (by positivity) (by positivity) hb
    have hx := ih (h.restrict ha.2) ha.1 h₁
    have hy := h.increment ha h₂
    rw [pow_succ]
    linarith only [segment_add h.weight ha,hx,hy]

theorem Subsolution.bound (h : Subsolution B₂ Z C s t) (ht : s ≤ t)
    (n : ℕ) (hb : (∫ r in Ioc s t, B₂ r) ≤ (n:ℝ)/2) :
    Z t ≤ 2^n*C :=
  (h.estimate t ⟨ht,le_rfl⟩).trans (h.growth ht n hb)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
