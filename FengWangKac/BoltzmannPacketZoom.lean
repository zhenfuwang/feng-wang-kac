import FengWangKac.BoltzmannPacketProbe

/-! # Scaling smooth velocity tests and tracking the exact Hessian cost -/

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

def zoom (s : ℝ) (z : Velocity) (P : Velocity → E) (v : Velocity) := P (s • (v-z))

theorem zoom_smooth (s : ℝ) (z : Velocity) (h : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (zoom s z ψ) :=
  h.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem zoom_compact (hs : 0 < s) (z : Velocity) (h : HasCompactSupport ψ) :
    HasCompactSupport (zoom s z ψ) := by
  have hi := (h.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne')).comp_homeomorph
    (Homeomorph.addRight (-z))
  change HasCompactSupport (fun v => ψ (s • (v-z)))
  simp only [sub_eq_add_neg]
  exact hi

theorem zoom_deriv {P : Velocity → E} (h : Differentiable ℝ P) (s : ℝ) (z v : Velocity) :
    HasFDerivAt (zoom s z P) (s • fderiv ℝ P (s • (v-z))) v := by
  have hx : HasFDerivAt (fun w : Velocity => s • (w-z))
      (s • ContinuousLinearMap.id ℝ Velocity) v :=
    ((hasFDerivAt_id v).sub_const z).fun_const_smul s
  convert (h (s • (v-z))).hasFDerivAt.comp v hx using 1
  ext w
  simp

theorem zoom_curvature (hs : 0 < s) (z : Velocity) (hd : ContDiff ℝ 2 ψ) (ha : Curvature ψ A) :
    Curvature (zoom s z ψ) (A*s^2) := by
  have hd₁ := hd.differentiable (by norm_num)
  have hd₂ := (hd.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hx : fderiv ℝ (zoom s z ψ) = fun v => s • zoom s z (fderiv ℝ ψ) v :=
    funext fun v => (zoom_deriv hd₁ s z v).fderiv
  intro v
  rw [hx,((zoom_deriv hd₂ s z v).fun_const_smul s).fderiv]
  have hA := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (ha 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro w
  simp only [ContinuousLinearMap.smul_apply]
  have h := (fderiv ℝ (fderiv ℝ ψ) (s • (v-z))).le_opNorm w
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.le]
  linarith only [mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg w))) (sq_nonneg s)]

theorem scale_cover (hc : Cover ψ H₁ H₂ A) (hs : 0 < s)
    (hz : ∀ v ∈ H₃, s • (v-z) ∈ H₁) {U : Set Velocity}
    (hu : ∀ v : Velocity, s • (v-z) ∈ H₂ → v ∈ U) (hd : A*s^2 ≤ B) :
    Cover (zoom s z ψ) H₃ U B where
  bounds := fun _ => hc.bounds _
  support := fun v hv => hu v (hc.support _ hv)
  one := fun v hv => hc.one _ (hz v hv)
  smooth := zoom_smooth s z hc.smooth
  compact := zoom_compact hs z hc.compact
  curvature := fun v => (zoom_curvature hs z hc.two hc.curvature v).trans hd

end Packets

end FengWangKac.Boltzmann
