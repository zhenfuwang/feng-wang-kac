import FengWangKac.BoltzmannPacketDistance

/-! # First variation at the initial product law with a quadratic time remainder -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

structure Start (curve : ℝ → Measure Velocity) (μ : Measure Velocity) (T L : ℝ) : Prop where
  time : 0 < T
  nonneg : 0 ≤ L
  initial : curve 0 = μ
  probability : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (curve t)
  close : ∀ t ∈ Icc 0 T, Close (curve t) μ (L*t)

structure WeakTest (curve : ℝ → Measure Velocity) (t : ℝ) (G : Pair → ℝ)
    (ψ : Velocity → ℝ) : Prop where
  integrable : IntervalIntegrable (fun r => meanPair G (curve r) (curve r)) volume 0 t
  equation : (∫ v, ψ v ∂curve t) - (∫ v, ψ v ∂curve 0) =
    ∫ r in (0:ℝ)..t, meanPair G (curve r) (curve r)

theorem Start.initial_prob (h₀ : Start curve μ T L) : IsProbabilityMeasure μ :=
  h₀.initial ▸ h₀.probability 0 ⟨le_rfl,h₀.time.le⟩

theorem Start.taylor (h₀ : Start curve μ T L) (ht : t ∈ Icc 0 T)
    (he : WeakTest curve t G₁ ψ) (hs : ∀ p, G₁ p.swap = G₁ p) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Icc 0 t, Rows G₁ (curve r) B) :
    |(∫ v, ψ v ∂curve t) - (∫ v, ψ v ∂μ) - t*meanPair G₁ μ μ| ≤ 2*B*L*t^2 := by
  haveI := h₀.initial_prob
  have hi := hb 0 ⟨le_rfl,ht.1⟩
  have hu := he.equation
  rw [h₀.initial] at hi hu
  rw [hu,← Real.norm_eq_abs,show t*meanPair G₁ μ μ = ∫ _ in (0:ℝ)..t, meanPair G₁ μ μ by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul],
    ← intervalIntegral.integral_sub he.integrable intervalIntegrable_const]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*B*(L*t)) ?_) ?_
  · intro r hr
    rw [Set.uIoc_of_le ht.1] at hr
    have hr' : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
    haveI := h₀.probability r hr'
    rw [Real.norm_eq_abs]
    exact ((h₀.close r hr').square hs (hb r ⟨hr.1.le,hr.2⟩) hi).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr.2 h₀.nonneg) (by positivity))
  rw [sub_zero,abs_of_nonneg ht.1]
  exact le_of_eq (by ring)

structure Early (b : Angular) (γ : ℝ) (curve : ℝ → Measure Velocity)
    (μ : Measure Velocity) (T L D : ℝ) : Prop extends Start curve μ T L where
  bounded : ∀ t ∈ Icc 0 T, Capped (curve t) D
  weak : ∀ t ∈ Icc 0 T, ∀ ψ : Velocity → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    WeakTest curve t (variation b γ ψ) ψ

theorem Early.taylor (he : Early b γ curve μ T L D) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc 0 T) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hA : Curvature ψ A) :
    |(∫ v, ψ v ∂curve t) - (∫ v, ψ v ∂μ) - t*meanPair (variation b γ ψ) μ μ| ≤
      2*(A*rowCost b γ D)*L*t^2 := by
  have ha := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (hA 0)
  exact he.toStart.taylor ht (he.weak t ht ψ hd hc) (variation_symmetric _ _ _)
    (mul_nonneg ha (rowCost_pos _ _ (he.bounded t ht).nonneg).le)
    (fun r hr => variation_rows (he.bounded r ⟨hr.1,hr.2.trans ht.2⟩) hb hγ
      (hd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hA)

end Packets

end FengWangKac.Boltzmann
