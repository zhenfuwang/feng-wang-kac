import FengWangKac.BoltzmannHSUsDrift

/-! # Subcritical-in-time moments of the velocity suprema uniformly in viscosity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Peaks
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity
variable {Y₀ κ : ℝ}
theorem scheme_bound (H : Balance γ ν₀ σ k) (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Scheme b γ f) (hT : 0 ≤ T) :
    ∃ R > (0:ℝ), ∀ n, Expected (volume.restrict (Icc 0 T))
      (fun t => height (S.path n t)^(q-p)) R := by
  obtain ⟨G,hG,hd⟩ := full_drift H hp hq hu hb S hT
  obtain ⟨c,hc,A,_,hl⟩ := scheme_floor S hT
  have hp' := (mul_pos H.positive H.exponent).trans hp
  let R := (c^(-p) + p*G*(T+2*Fisher.information f))/(p/2)
  refine ⟨max R 1,lt_max_of_lt_right one_pos,fun n => ?_⟩
  obtain ⟨_,_,_,_,hb',_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hs⟩ := S.regular n T hT
  have hh := (height_continuous hs hb'.folded (S.kinetic n)).rpow_const
    (p := q-p) (fun _ _ => Or.inr (sub_nonneg.mpr hq.le))
  refine ⟨hh.integrableOn_Icc,le_trans ?_ (le_max_left _ _)⟩
  have ha := compare hs hb'.folded (S.kinetic n) hp' hq (hd n) 0
  have hi := Fisher.Center.bound hs hb' (S.kinetic n) (S.gap n) (Scheme.square γ n)
    (right_mem_Icc.mpr hT)
  rw [S.initial] at hi
  have hm : c ≤ S.path n T 0 := by simpa [bell] using hl n T (right_mem_Icc.mpr hT) 0
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
  exact (le_div_iff₀' (half_pos hp')).mpr (ha.trans
    (add_le_add (Real.rpow_le_rpow_of_nonpos hc hm (neg_nonpos.mpr hp'.le))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (mul_pos hp' hG).le)))

theorem exponents (H : Balance γ ν₀ σ k) (hα : 0 < α)
    (ha : α < (ν₀-σ)/(1-σ)) :
    ∃ p q : ℝ, σ*k < p ∧ p < q ∧ q < ν₀*k ∧ q-p = α := by
  have hk : 0 < 1-σ := sub_pos.mpr (H.gap.trans H.angle.2)
  have he : σ*k < ν₀*k-α := by
    apply lt_of_mul_lt_mul_left _ hk.le
    have hi := (lt_div_iff₀ hk).mp ha
    linarith only [hi,congrArg (fun x => ν₀*x) H.scale,congrArg (fun x => σ*x) H.scale]
  obtain ⟨p,hp,hu⟩ := exists_between he
  exact ⟨p,p+α,hp,lt_add_of_pos_right _ hα,by linarith,by ring⟩

theorem uniform_integral (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) (hT : 0 ≤ T) (hα : 0 < α)
    (ha : α < (ν₀-σ)/(1-σ)) :
    ∃ R > (0:ℝ), ∀ n, Expected (volume.restrict (Icc 0 T))
      (fun t => height (S.path n t)^α) R := by
  obtain ⟨p,q,hp,hq,hu,rfl⟩ := exponents H hα ha
  exact scheme_bound H hp hq hu hb S hT

end FengWangKac.Boltzmann.Continuation.Partial.Peaks
