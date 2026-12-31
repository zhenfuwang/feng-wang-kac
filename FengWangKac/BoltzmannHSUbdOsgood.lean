import FengWangKac.BoltzmannHSUbcStability

/-! # Osgood uniqueness by linearly growing rates and exponentially decaying transfer errors -/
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

def Osgood (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (Z : ℝ → ℝ) (s t : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Control b γ u (fun r => n * Z r)
    (fun r => ((1:ℝ)/4)^n * Z r) s t

theorem Osgood.integrable (h : Osgood b γ u Z s t) : IntegrableOn Z (Ioc s t) := by
  simpa only [Nat.cast_one,one_mul] using (h 1 le_rfl).rate

theorem Osgood.restrict (h : Osgood b γ u Z s t)
    (h' : Ioc a A ⊆ Ioc s t) : Osgood b γ u Z a A :=
  fun n hn => (h n hn).restrict h'

theorem Mixture.short (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Osgood b γ u Z s t)
    (hZ : (∫ r in Ioc s t, Z r) ≤ 1/2) (hz : mixtureGap A₀ u s = 0) :
    mixtureGap A₀ u t = 0 := by
  let C := (∫ r in Ioc s t, Z r) * (1+I^2)
  have hl : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
        (by norm_num)).mul_const C
  refine le_antisymm (ge_of_tendsto hl ?_) (A₀.gap_range H (hs.trans ht)).1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hB : (∫ r in Ioc s t, n*Z r) ≤ (n:ℝ)/2 := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg n)).trans_eq (by ring)
  refine (A₀.stability H hs ht (hr n hn) n hB).trans_eq ?_
  rw [hz,zero_add,integral_const_mul,← mul_assoc,← mul_assoc,← mul_pow]
  norm_num [C]
  ring

theorem Mixture.extend (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Osgood b γ u Z s t)
    (hz : mixtureGap A₀ u s = 0) (n : ℕ)
    (hn : (∫ r in Ioc s t, Z r) ≤ (n:ℝ)/2) : mixtureGap A₀ u t = 0 := by
  induction n generalizing t with
  | zero =>
    exact A₀.short H hs ht hr (hn.trans (by norm_num)) hz
  | succ n ih =>
    rw [Nat.cast_succ,add_div] at hn
    obtain ⟨a,ha,h₁,h₂⟩ := budget_split hr.integrable ht (by positivity) (by positivity) hn
    have hx := ih ha.1 (hr.restrict (Ioc_subset_Ioc_right ha.2)) h₁
    exact A₀.short H (hs.trans ha.1) ha.2 (hr.restrict (Ioc_subset_Ioc_left ha.1)) h₂ hx

theorem Mixture.osgood (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Osgood b γ u Z s t)
    (hz : mixtureGap A₀ u s = 0) : mixtureGap A₀ u t = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*∫ r in Ioc s t, Z r)
  exact A₀.extend H hs ht hr hz n (by linarith)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
