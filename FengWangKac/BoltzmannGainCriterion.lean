import FengWangKac.BoltzmannFiniteRate

/-! # An inverse-particle rate from the integrated large-change gain norm -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

structure GainControl (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ)
    (rate : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable rate volume 0 T
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ rate t
  bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (squareGain (largeRate b γ) (u t)) ∧
    gainNorm (largeRate b γ) (u t) ≤ rate t

def gainCoefficient (B : ℝ) (rate : ℝ → ℝ) (t : ℝ) := B + 3*rate t + 1

theorem root_budget (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) :
    ∃ B > 0, ∀ {u : ℝ → Velocity → ℝ} {T A : ℝ} {rate : ℝ → ℝ},
      LogSolution b γ u T c C a A L → GainControl b γ u T rate →
      ∀ {n : ℕ}, 2 ≤ n →
      ProductionBudget b γ u T (tailLevel C a) n (gainCoefficient B rate) (fun _ => 0) := by
  obtain ⟨B,hB,hp⟩ := root_production hc hC ha hl hγ hb (tailLevel_pos hC ha).le
  refine ⟨B,hB,?_⟩
  intro u T A rate hu hg n hn
  have hi : IntervalIntegrable (fun _ => B) volume 0 T := intervalIntegrable_const
  have hj : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 T := intervalIntegrable_const
  refine ⟨(hi.add (hg.integrable.const_mul 3)).add hj,
    intervalIntegrable_const,fun t ht => le_add_of_nonneg_left
      (add_nonneg hB.le (mul_nonneg (by norm_num) (hg.nonneg t ht))),fun _ _ => le_rfl,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hg.bound] with t ht hv
  intro ε he x hx k
  have hf := hu.slice t (Ioc_subset_Icc_self ht)
  have hF := hx.entropy (lowEnergy_sector _ _) hf.density hf.bounds
  rw [gainCoefficient,add_sub_cancel_right,add_zero]
  exact (hp hf hv.1 (he.part hγ) hn hx k).trans
    (mul_le_mul_of_nonneg_right (by gcongr; exact hv.2) (entropyScale_nonneg hF))

theorem inverse_of_gain_control (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (T A : ℝ) (rate : ℝ → ℝ) :
    ∃ K > 0, ∀ {u : ℝ → Velocity → ℝ} (hu : LogSolution b γ u T c C a A L),
      GainControl b γ u T rate → ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧ FiniteRate X u T (K/n) := by
  obtain ⟨B,_,hp⟩ := root_budget hc hC ha hl hγ hb
  let K := (3+(0:ℝ))*exp (∫ r in (0:ℝ)..T, gainCoefficient B rate r) + tailError c C a A
  refine ⟨1+|K|,by positivity,?_⟩
  intro u hu hg n hn
  have hu' := (hp hu hg hn).uniform hu hγ hb.folded hn (D := 0) (by simp)
  exact ⟨hu.initial.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos,
    hu'.mono (div_le_div_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg n))⟩

end FengWangKac.Boltzmann
