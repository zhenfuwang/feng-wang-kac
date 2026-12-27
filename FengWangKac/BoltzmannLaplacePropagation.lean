import FengWangKac.BoltzmannGeneratorMaximum
import FengWangKac.BoltzmannFamilyMaximum

/-! # Propagation of joint Laplace bounds at each fixed kinetic energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

def JointLaplace (F : Configuration n → ℝ) (C a : ℝ) :=
  ∀ Ξ, laplaceMean F Ξ ≤ C * exp (a * totalKinetic Ξ / 2)

/-- The shell bound can have an arbitrary dependence on energy. -/
theorem SectorLaw.propagate_shell (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t)
    (Ξ : Configuration n)
    (h0 : ∀ V, totalKinetic V = totalKinetic Ξ → laplaceMean x V ≤ C) :
    laplaceMean ((particleForm hn hw).flow t x) Ξ ≤ C := by
  let E := {V : Configuration n // totalKinetic V = totalKinetic Ξ}
  let Y := dualCurve (particleForm hn hw) x
  refine family_maximum (ι := E) (Y := fun s V => Y s V.1)
    (D := exp (n*R^2 + totalKinetic Ξ)) (masterCap_nonneg hn hw.nonneg) ht ?_ ?_ ?_ ?_ ⟨Ξ,rfl⟩
  · exact fun V => (hx.dual_continuous hs hn hw V.1).mono (fun _ h => h.1)
  · intro V
    simpa only [Y,dualCurve,Form.flow_zero] using h0 V.1 V.2
  · intro s hs' V
    exact (hx.dual_bound hs hn hw V.1 hs'.1).trans_eq (by rw [V.2])
  · intro s hs' M hM V
    exact ⟨_,hx.dual_derivative hs hW hn hw V.1 hs'.1,
      master_maximum (F := Y s) hw hn V.2 (fun U hU => hM ⟨U,hU⟩)⟩

theorem SectorLaw.propagate_laplace (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t)
    (h0 : JointLaplace x C a) :
    JointLaplace ((particleForm hn hw).flow t x) C a := by
  intro Ξ
  exact hx.propagate_shell hs hW hn hw ht Ξ (fun V hv => (h0 V).trans_eq (by rw [hv]))

end FengWangKac.Boltzmann
