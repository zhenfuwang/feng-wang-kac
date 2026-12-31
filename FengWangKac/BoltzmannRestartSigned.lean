import FengWangKac.BoltzmannRestartIteration

/-! # One-sided comparison using an integrable lower bound on the derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

variable {q₀ Y P₀ : ℝ → ℝ}

/-- The comparison needs control only of downward motion. The majorant may
fail on a null set since the observable is differentiable at every interior time. -/
theorem signed_FTC (hq : ContinuousOn q₀ (Icc s t)) (hst : s ≤ t)
    (hd : ∀ x ∈ Ioo s t, DifferentiableAt ℝ q₀ x)
    (hi : IntegrableOn Y (Ioc s t))
    (he : ∀ᵐ x ∂volume.restrict (Ioc s t), -deriv q₀ x ≤ Y x) :
    q₀ s ≤ q₀ t + ∫ x in Ioc s t, Y x := by
  let g := fun x => min (-Y x) (deriv q₀ x)
  have heq : g =ᵐ[volume.restrict (Ioc s t)] fun x => -Y x := by
    filter_upwards [he] with x hx
    exact min_eq_left (by linarith)
  have hg : IntegrableOn g (Ioc s t) := hi.neg.congr heq.symm
  have hh := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst hq
    (fun x hx => (hd x hx).hasDerivAt.hasDerivWithinAt)
    ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hg) (fun x _ => min_le_right (-Y x) _)
  rw [intervalIntegral.integral_of_le hst,integral_congr_ae heq,integral_neg] at hh
  linarith

theorem signed_chain (hq : ContinuousOn q₀ (Icc 0 T)) (hT : 0 ≤ T)
    (hd : ∀ x ∈ Ioo 0 T, DifferentiableAt ℝ q₀ x)
    (hn : ∀ x ∈ Icc 0 T, 0 ≤ q₀ x)
    (hy : IntegrableOn Y (Ioc 0 T)) (h₀ : ∀ᵐ y ∂volume.restrict (Ioc 0 T), 0 ≤ Y y)
    (hp : IntegrableOn P₀ (Ioc 0 T)) (hp₀ : ∀ y, 0 ≤ P₀ y)
    (he : ∀ᵐ x ∂volume.restrict (Ioc 0 T),
      -deriv q₀ x ≤ j₁ * Y x * q₀ x + P₀ x) :
    Chain q₀ (accumulated Y) T j₁ (accumulated P₀ T) := by
  have hc' : 0 ≤ accumulated P₀ T := integral_nonneg hp₀
  refine ⟨hn,hq,accumulated_continuous hy hT,accumulated_mono hy h₀,by positivity,?_⟩
  intro s t hs hst ht M hM
  have hsub : Ioc s t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc hs ht
  have hi : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have ho : Ioo s t ⊆ Ioo (0:ℝ) T := Ioo_subset_Ioo hs ht
  have hY := Integrable.const_mul (hy.mono_set hsub) (j₁:ℝ)
  have h₁ : IntegrableOn (fun x => j₁ * Y x * M) (Ioc s t) := hY.mul_const _
  have h₄ := hp.mono_set hsub
  refine (signed_FTC (hq.mono hi) hst (fun x hx => hd x (ho hx))
    (h₁.add h₄) ?_).trans ?_
  · have hl := ae_mono (Measure.restrict_mono_set volume hsub)
    filter_upwards [he.filter_mono hl,h₀.filter_mono hl,ae_restrict_mem measurableSet_Ioc]
      with x hx hy' hx'
    refine hx.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (hM x (Ioc_subset_Icc_self hx'))
      (by positivity)) le_rfl
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₄,integral_mul_const,integral_const_mul,← add_assoc,
    accumulated_sub hy hs hst ht]
  refine add_le_add le_rfl ?_
  exact setIntegral_mono_set hp (ae_of_all _ hp₀) (Eventually.of_forall hsub)

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
