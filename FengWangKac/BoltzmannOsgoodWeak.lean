import FengWangKac.BoltzmannOsgoodTail

/-! # A small weak L1 bound on collision increments to the right of each time -/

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

theorem Turns.mono (h : Turns b γ f B) (hb : B ≤ K) : Turns b γ f K := by
  intro w
  obtain ⟨G,hi,he⟩ := h w
  exact ⟨G,hi.trans hb,he⟩

theorem cap_far (H : S.Limit φ u) (ht : 0 ≤ t)
    (hK : cutRate b (information f) ≤ K) (n : ℕ)
    (h : Turns b γ (u t) (K*Z t)) :
    FarTurns b γ (u t) (cutRadius γ n) (K*capRate Z (cutRatio γ^n) t) := by
  unfold capRate
  rcases le_total (Z t) (cutRatio γ^n) with hi|hi
  · rw [min_eq_left hi]
    exact h.far (H.density t ht) _
  rw [min_eq_right hi]
  exact (universal_truncation H ht n).mono
    (mul_le_mul_of_nonneg_right hK (pow_nonneg (cutRatio_pos _).le _))

theorem TailBound.far (h : TailBound s t Z ε) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ha : γ < -2) (hm : Measurable Z) (hn : ∀ r, 0 ≤ Z r)
    (hk : 0 ≤ K) (hK : cutRate b (information f) ≤ K)
    (he : K*(cutRatio γ * ε) ≤ 1/8)
    (hr : ∀ᵐ r ∂volume.restrict (Ioc s t), Turns b γ (u r) (K*Z r)) :
    FarControl b γ u s t := by
  have hb := cutRatio_gt S.soft ha
  have hp := cutRatio_pos γ
  obtain ⟨N,hN⟩ := exists_nat_gt (8*(K*volume.real (Ioc s t)))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with n hN'
  refine ⟨fun r => K*capRate Z (cutRatio γ^n) r,
    (capRate_int hm hn (pow_nonneg hp.le n) _ _).const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.clipped hm hn hb.le n) hk).trans ?_
    have hl := hN.trans_le (Nat.cast_le.mpr hN')
    linarith only [hl,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with r ht' hh
  exact ⟨mul_nonneg hk (le_min (hn _) (pow_nonneg hp.le _)),
    cap_far H (hs.trans hh.1.le) hK n ht'⟩

def WeakTurnsAt (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ ε > 0, ∃ t > s, ∃ Z : ℝ → ℝ,
    Measurable Z ∧ (∀ r, 0 ≤ Z r) ∧ TailBound s t Z ε ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), Turns b γ (u r) (K*Z r)

theorem WeakTurnsAt.control (h : WeakTurnsAt b γ u s) (H : S.Limit φ u)
    (ha : γ < -2) (hs : 0 ≤ s) : ∃ t > s, ShortControl b γ u s t := by
  obtain ⟨K,hk,ht⟩ := h
  let B := max 1 (max K (cutRate b (information f)))
  have hp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hh : cutRate b (information f) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hK : K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb := cutRatio_pos γ
  obtain ⟨t,ht,Z,hm,hn,he,hr⟩ := ht (1/8/(B*cutRatio γ)) (by positivity)
  refine ⟨t,ht,(he.far H hs ha hm hn hp.le hh ?_ ?_).short H hs⟩
  · rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : B*cutRatio γ ≠ 0)]
  filter_upwards [hr] with r hx
  exact hx.mono (mul_le_mul_of_nonneg_right hK (hn r))

def WeakTurns (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s ≥ 0, WeakTurnsAt b γ u s

theorem WeakTurns.control (h : WeakTurns b γ u) (H : S.Limit φ u)
    (ha : γ < -2) : RightControl b γ u :=
  fun s hs => (h s hs).control H ha hs

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
