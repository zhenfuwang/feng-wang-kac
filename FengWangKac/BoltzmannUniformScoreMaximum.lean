import FengWangKac.BoltzmannUniformScoreScheme

/-! # Uniform polynomial Fisher bounds by comparison at a time maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

open Fisher.PowerWeight PolynomialLimit
variable (j₀ : ℕ)

theorem at_maximum (S : Scheme b γ f) (n : ℕ) (ht : 0 < t)
    (hm : ∀ s ∈ Icc 0 t, info j₀ (S.path n s) ≤ info j₀ (S.path n t)) :
    PolynomialLimit.dissipation j₀ S n t/4 ≤
      PowerWeight.charge j₀ (2*PowerWeight.price j₀ (S.law n) (exponent γ n)) 3 (S.path n t) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht.le
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hh := Retained.left_comparison j₀ (J := fun _ => 0) (d := 0)
    hu hb (S.kinetic n) hν (S.gap n) (Scheme.square γ n) (right_mem_Ioc.mpr ht)
    (hasDerivWithinAt_const _ _ _) (by
      filter_upwards [Ico_mem_nhdsLT ht] with s hs
      simpa only [add_zero] using hm s (Ico_subset_Icc_self hs))
  rw [zero_add,sub_nonneg] at hh
  exact hh

theorem absorb_maximum (hP : 0 < P) (h₁ : d/4 ≤ P*(1+I))
    (h₂ : I ≤ 1/(8*P) * d + K) : I ≤ 1+2*K := by
  rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add] at h₂
  have hh := (le_div_iff₀ (by positivity : 0 < 8*P)).mp h₂
  apply le_of_mul_le_mul_left _ hP
  linarith only [hh,h₁]

/-- For every polynomial weight the same constant works for all nonnegative times
and all approximating equations. -/
theorem uniform (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ n t, 0 ≤ t → info j₀ (S.path n t) ≤ B := by
  obtain ⟨P,hP,hp⟩ := charge_control j₀ S
  obtain ⟨K,hK,hk⟩ := absorption j₀ S hb (by positivity : 0 < 1/(8*P))
  refine ⟨max (info j₀ f) (1+2*K),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro n T hT
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (info_continuous j₀ hu)
  refine (hm (right_mem_Icc.mpr hT)).trans ?_
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simp only [S.initial]
    exact le_max_left _ _
  refine le_trans (absorb_maximum hP ?_ (hk n t ht.1)) (le_max_right _ _)
  exact (at_maximum j₀ S n he fun s hs => hm (Icc_subset_Icc_right ht.2 hs)).trans
    (hp n t ht.1)

theorem bounded_charge (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ n t, 0 ≤ t →
      PowerWeight.charge j₀ (2*PowerWeight.price j₀ (S.law n) (exponent γ n)) 3 (S.path n t) ≤ K := by
  obtain ⟨P,hP,hp⟩ := charge_control j₀ S
  obtain ⟨B,hB,hb'⟩ := uniform j₀ S hb
  exact ⟨P*(1+B),by positivity,fun n t ht => (hp n t ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb' n t ht)) hP.le)⟩

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
