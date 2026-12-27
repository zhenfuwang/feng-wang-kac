import FengWangKac.BoltzmannMarginalRatio

/-! # The time integral of the gain-to-density ratio at every velocity -/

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

def gainTimeCost (L c C a A B K T : ℝ) :=
  logOscillation c C A + T*lossCoefficient L C a B K

theorem gainTimeCost_nonneg (hl : 0 ≤ L) (c : ℝ) (hC : 0 ≤ C)
    (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ gainTimeCost L c C a A B K T :=
  add_nonneg (logOscillation_nonneg _ _ hA)
    (mul_nonneg hT (lossCoefficient_nonneg hl hC ha hB hK))

theorem LogSolution.gain_time (h : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : b.Folded) (hw : (largePart (full b γ) τ).pair.Bounded K) (v : Velocity) :
    Expected (volume.restrict (Ioc 0 T))
      (fun t => marginalRatio (largePart (full b γ) τ) (freeze u T t) v)
      (gainTimeCost L c C a A b.betaTwo K T * linearEnergy v) := by
  have ht := h.time
  have hp (t) (hh : t ∈ Icc 0 T) := (h.slice t hh).density.pos v
  obtain ⟨hi,he⟩ := Sharp.log_integral_chain (z := fun t => u t v) ht (h.integrable v)
    hp (h.equation v)
  have he' := he T (right_mem_Icc.mpr ht)
  rw [intervalIntegral.integral_of_le ht] at he'
  let M := lossCoefficient L C a b.betaTwo K * linearEnergy v
  let g := fun t => (u t v)⁻¹ * softQ b γ (u t) v
  have hu : Expected (volume.restrict (Ioc 0 T)) g (logOscillation c C A * linearEnergy v) := by
    refine ⟨hi.1,?_⟩
    have hz := log_change (h.slice _ (right_mem_Icc.mpr ht)).bounds h.initial.bounds v
    unfold g
    linarith only [hz,he']
  have hx : Expected (volume.restrict (Ioc 0 T)) (fun _ => M) (T*M) := by
    refine ⟨integrable_const _,le_of_eq ?_⟩
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_zero]
  have hm : Measurable (fun t => marginalRatio (largePart (full b γ) τ) (freeze u T t) v) :=
    (measurable_time_ratio _ h.curve.measurable).comp (measurable_id.prodMk measurable_const)
  rw [gainTimeCost,add_mul,mul_assoc T]
  refine (hu.add hx).mono_ae hm ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
    exact marginalRatio_nonneg _ (h.curve.density _ (Ioc_subset_Icc_self hh)) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
  rw [freeze_eq u (Ioc_subset_Icc_self hh)]
  exact (h.slice _ (Ioc_subset_Icc_self hh)).marginal_control hγ hb hw v

theorem LogSolution.ratio_time (h : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hd : ∀ z, W z ≤ largeRate b γ z) (v : Velocity) :
    Expected (volume.restrict (Ioc 0 T))
      (fun t => marginalRatio W (freeze u T t) v)
      (gainTimeCost L c C a A b.betaTwo (largeFrequency b γ 1) T * linearEnergy v) := by
  have hw := largeRate_bounded hb hγ
  have hm : Measurable (fun t => marginalRatio W (freeze u T t) v) :=
    (measurable_time_ratio _ h.curve.measurable).comp (measurable_id.prodMk measurable_const)
  refine (h.gain_time hγ hb.folded (τ := 1) hw v).mono_ae hm ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
    exact marginalRatio_nonneg _ (h.curve.density _ (Ioc_subset_Icc_self hh)) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
  rw [freeze_eq u (Ioc_subset_Icc_self hh)]
  exact ratio_of_part (h.slice _ (Ioc_subset_Icc_self hh)) hw hd v

end FengWangKac.Boltzmann
