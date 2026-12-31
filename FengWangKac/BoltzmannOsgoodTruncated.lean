import FengWangKac.BoltzmannOsgoodScales

/-! # A sufficient logarithmic bound on the collision integrals away from equal velocities -/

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
open Continuation.PairLimit
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

theorem FarTurns.mono (h : FarTurns b γ f ρ B) (hb : B ≤ K) : FarTurns b γ f ρ K := by
  intro w
  obtain ⟨G,hi,he⟩ := h w
  exact ⟨G,hi.trans hb,he⟩

def cutRate (b : Angular) (I : ℝ) := 8*I*ClassicalUpgrade.moment b

theorem universal_truncation (H : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    FarTurns b γ (u t) (cutRadius γ n) (cutRate b (information f) * cutRatio γ ^ n) := by
  intro w
  let L := cutRatio γ ^ n
  have hL : 0 < L := pow_pos (cutRatio_pos _) _
  refine ⟨fun s => 8*information f*L*s,⟨S.base.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,cutRate,ClassicalUpgrade.moment]
    exact le_of_eq (by unfold L; ring)
  filter_upwards [angleMeasure_range S.base.folded] with s hs
  have hp := (inverse_of_limit H ht).potential w
  have hm := rimPower_pre (H.density _ ht) hp (show 2*γ+2 ≤ -2 by linarith [S.soft.2])
    (half_pos (cutRadius_pos γ n))
  rw [cutRadius_power] at hm
  refine (rimBend_limit H ht hm (cutRadius_pos _ _) hs hL).trans (le_of_eq ?_)
  change 4*(L*information f + L⁻¹*(L^2*information f))*s = _
  field_simp
  ring

def FarControl (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc s t) ∧
    (∫ r in Ioc s t, B r) ≤ (n:ℝ)/4 ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ B r ∧ FarTurns b γ (u r) (cutRadius γ n) (B r)

theorem FarControl.short (hr : FarControl b γ u s t) (H : S.Limit φ u)
    (hs : 0 ≤ s) : ShortControl b γ u s t := by
  let C := cutPrice b γ (information f)
  refine ⟨fun n => (1/4:ℝ)^n * (volume.real (Ioc s t)*C),?_,?_⟩
  · have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
      (by norm_num)).mul_const (volume.real (Ioc s t)*C)
    rw [zero_mul] at hl
    refine hl.congr (fun n => ?_)
    rw [← mul_assoc (2^n),← mul_pow]
    norm_num
  apply Frequently.mono hr
  rintro n ⟨B,hi,hb,hh⟩
  refine ⟨fun r => 2*B r,fun _ => discarded b γ (information f) (cutRadius γ n),
    ⟨hi.const_mul _,integrableOn_const measure_Ioc_lt_top.ne,?_⟩,?_,?_⟩
  · filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r h h'
    exact ⟨mul_nonneg zero_le_two h.1,mul_nonneg
      (discardedCost_nn S.base (cutRadius_pos _ _) γ) (sq_nonneg _),
      h.2.transferAt H (hs.trans h'.1.le) (cutRadius_pos _ _)⟩
  · rw [integral_const_mul]
    linarith only [hb]
  rw [setIntegral_const,smul_eq_mul,discarded_radius b S.soft]
  exact le_of_eq (by unfold C; ring)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
