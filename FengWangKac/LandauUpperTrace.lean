import FengWangKac.LandauLocalNorms
import FengWangKac.HigherTrace
import FengWangKac.LocalLandauFinite
import FengWangKac.LandauSmoothTrace

/-!
# Initial upper control on bounded velocity sets

The upper trace concerns the scalar normalized square of the second
derivatives. The initial bound is enlarged by one to allow a continuous
trace as a special case. Every velocity ball may use a different time
interval to verify the same bound.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
open Higher

def initialRatioBound (a : InitialBounds) := 3 * (a.L₂ + a.L₁ ^ 2) ^ 2 + 1

theorem initialRatioBound_pos (a : InitialBounds) : 0 < initialRatioBound a := by
  unfold initialRatioBound
  positivity

theorem InitialDensity.ratio_lt {a : InitialBounds} {g : Velocity → ℝ}
    (h : InitialDensity a g) (v : Velocity) :
    hessianRatio g v / bracket v ^ 4 < initialRatioBound a :=
  (h.hessianRatio_bound v).trans_lt (lt_add_one _)

structure LandauUpperTrace (a : InitialBounds) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  local_norms : LocallyBoundedLandau u
  trace : HessianRatioTrace u (initialRatioBound a)

namespace LandauUpperTrace

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem positive_of_control (h : IsClassicalLandauSolution u σ) (hi : InitialControl a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∀ t, 0 ≤ t → ∀ v, 0 < u t v := by
  have hu := h.local_upper_of_control hi hb
  intro t ht
  obtain ⟨_,_,_,_,hg⟩ := h.profiles_of_upper_control hi (h.mass_of_upper_control hi hs hu) hu t ht
  exact (hg t ht le_rfl).pos

theorem positive_profiles (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∀ t, 0 ≤ t → ∀ v, 0 < u t v :=
  positive_of_control h hi.control hs hb

theorem of_smooth (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u)
    (h₂ : ContDiffOn ℝ (1+1) (Function.uncurry u) (Ici 0 ×ˢ univ)) :
    LandauUpperTrace a u := by
  have hp := positive_profiles h hi hs hb
  have hh := continuousOn_logHessian_of_smooth h₂ hp
  have hc := (contDiffOn_logGradient_of_smooth h₂ hp).continuousOn
  have hr := hi.continuousOn_hessianRatio hs (fun t ht => hp t ht.le) hc hh
  exact ⟨hi,⟨σ,h⟩,hs,hb,HessianRatioTrace.of_continuous hr hi.ratio_lt⟩

theorem pos (h : LandauUpperTrace a u) : ∀ t, 0 ≤ t → ∀ v, 0 < u t v :=
  positive_profiles h.classical.choose_spec h.initial h.smooth h.local_norms

end LandauUpperTrace

end FengWangKac
