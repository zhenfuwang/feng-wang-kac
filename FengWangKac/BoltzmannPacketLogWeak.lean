import FengWangKac.BoltzmannPacketSoftTest

/-! # From the density equation to the weak tests in the packet lower bound -/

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

theorem log_test_integrable (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) (hc : Continuous ψ) (hi : Integrable ψ) :
    Integrable (fun z : ℝ × Velocity => ψ z.2 * softQ b γ (freeze u T z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  refine ((hi.norm.mul_const (densityBound L C a b.betaTwo)).comp_snd
    (volume.restrict (Ioc 0 t))).mono'
      ((hc.measurable.comp measurable_snd).mul
        (measurable_softQ b γ h.curve.measurable)).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 t)).prod volume, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)
  filter_upwards [hh] with z hz
  rw [freeze_eq u hz,norm_mul,Real.norm_eq_abs (softQ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left ((h.slice _ hz).collision_bound hb hγ _) (norm_nonneg _)

theorem log_weak_test (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) (hd : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) :
    WeakTest (fun r => velocityLaw (u r)) t (variation b γ ψ) ψ := by
  have hd₂ : ContDiff ℝ 2 ψ := hd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hc := hd.continuous
  have hj : Integrable ψ := hc.integrable_of_hasCompactSupport hk
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hc
  obtain ⟨B,hB⟩ := ((hk.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    ((hd₂.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl)
  let F := fun r v => ψ v * softQ b γ (freeze u T r) v
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) :=
    log_test_integrable h hb hγ ht hc hj
  have he : (fun r => meanPair (variation b γ ψ) (velocityLaw (u r)) (velocityLaw (u r)))
      =ᵐ[volume.restrict (Ioc 0 t)] (fun r => ∫ v, F r v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
    unfold F
    rw [freeze_eq u hs]
    exact (soft_weak_test (h.slice r hs) hb hγ hd₂ hB hK hj).symm
  have hu (f : Velocity → ℝ) (hf : PositiveDensity f) : Integrable (fun v => ψ v * f v) :=
    hf.integrable.bdd_mul hc.aestronglyMeasurable ⟨K,hK⟩
  have hf := (h.slice t ht).density
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi.integral_prod_left.congr he.symm),?_⟩
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae he,
    integral_integral_swap (f := F) hi,velocityLaw_integral hf,
    velocityLaw_integral h.initial.density,← integral_sub (hu _ hf) (hu _ h.initial.density)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hh := h.frozen_equation v ht
  rw [freeze_eq u ht,freeze_eq u (left_mem_Icc.mpr h.time)] at hh
  dsimp only [F]
  rw [integral_const_mul,← mul_sub,hh,add_sub_cancel_left,intervalIntegral.integral_of_le ht.1]

end Packets

end FengWangKac.Boltzmann
