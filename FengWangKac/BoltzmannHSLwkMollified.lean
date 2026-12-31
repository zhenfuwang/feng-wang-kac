import FengWangKac.BoltzmannHSLwjBound
import FengWangKac.ParticleMollifier
import FengWangKac.ParticleFisher
import FengWangKac.MollifiedScore

/-! # Score Jensen inequality for mollified particle laws -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

variable {I : ℝ} {B : Configuration n → Configuration n}

/-- A global integrable majorant for the shifted density is enough for compactification. -/
structure Majorized (G : Configuration n → ℝ) (I : ℝ) : Prop where
  regular : ContDiff ℝ 2 G
  pos : ∀ V, 0 ≤ G V
  mem : MemLp G 2 volume
  cost : ∀ a, 0 < a → ∃ J, Integrable J ∧ (∫ V, J V) ≤ n*I ∧ ∀ V, density a G V ≤ J V

theorem mollify_nonneg (hf : ∀ᵐ V ∂volume, 0 ≤ F V) (m : ℕ) (V : Configuration n) :
    0 ≤ particleMollify m F V := by
  unfold particleMollify
  apply integral_nonneg_of_ae
  filter_upwards [hf] with W hw
  exact mul_nonneg (particleBump_nonneg _ _) hw

theorem mollify_test (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hb : HasWeakScore F B) (i : Fin n) (hs : Integrable (fun V => ‖B V i‖^2 * F V))
    (m : ℕ) (V : Configuration n) (z : Velocity) :
    2 * ⟪z,particleGradient (particleMollify m F) i V⟫_ℝ ≤
      ‖z‖^2 * particleMollify m F V + particleMollify m (fun W => ‖B W i‖^2 * F W) V := by
  have h₁ := particleMollify_integrand hi.locallyIntegrable m V
  have h₂ := particleMollify_integrand hs.locallyIntegrable m V
  have h₃ := particleMollify_integrand (hb.integrable i).locallyIntegrable m V
  rw [hb.particleGradient_mollify hi]
  unfold particleMollify
  rw [← integral_inner h₃,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₁.const_mul _) h₂]
  refine integral_mono_ae ((h₃.const_inner z).const_mul 2)
    ((h₁.const_mul _).add'' h₂) ?_
  filter_upwards [hn] with W hw
  simp only [real_inner_smul_right,smul_eq_mul]
  have h := mul_nonneg (mul_nonneg (particleBump_nonneg m (V-W)) hw)
    (sq_nonneg ‖z-B W i‖)
  rw [norm_sub_sq_real] at h
  linarith only [h]

private theorem shifted_dual {p d : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hy : ∀ z : Velocity, 2 * ⟪z,v⟫_ℝ ≤ ‖z‖^2 * p + d) :
    ‖v‖^2 / (a+p) ≤ d := by
  have h := hy ((a+p)⁻¹ • v)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at h
  have hm := (mul_le_mul_of_nonneg_left (show p ≤ a+p from le_add_of_nonneg_left ha.le)
    (mul_nonneg (sq_nonneg ((a+p)⁻¹)) (sq_nonneg ‖v‖)))
  have h₁ := h.trans (add_le_add hm le_rfl)
  have h₀ := add_pos_of_pos_of_nonneg ha hp
  field_simp at h₁ ⊢
  linarith only [h₁]

theorem mollify_majorized (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hm : MemLp F 2 volume) (hf : ParticleFisherBound F (√I)) (hI : 0 ≤ I) (m : ℕ) :
    Majorized (particleMollify m F) I := by
  refine ⟨(particleMollify_smooth hi.locallyIntegrable m).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)),mollify_nonneg hn m,
    particleMollify_memLp hm m,?_⟩
  obtain ⟨B,hb,hs⟩ := hf.exists_weakScore (sqrt_nonneg _) hi hn
  let J (i : Fin n) := particleMollify m (fun W => ‖B W i‖^2 * F W)
  have hj (i) : Integrable (J i) := particleMollify_integrable (hs i).1 m
  intro a ha
  refine ⟨fun V => ∑ i, J i V,integrable_finset_sum _ (fun i _ => hj i),?_,?_⟩
  · rw [integral_finset_sum _ (fun i _ => hj i)]
    calc
      _ ≤ ∑ _ : Fin n, I := Finset.sum_le_sum fun i _ => by
        rw [show (∫ V, J i V) = _ from particleMollify_integral (hs i).1 m]
        exact (hs i).2.trans_eq (Real.sq_sqrt hI)
      _ = _ := by simp
  · intro V
    rw [density,blockSum,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => shifted_dual (mollify_nonneg hn m V) ha
      (mollify_test hi hn hb i (hs i).1 m V)

end ParticleFI
end FengWangKac.Boltzmann
