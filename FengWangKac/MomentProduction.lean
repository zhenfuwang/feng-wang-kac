import FengWangKac.MomentSplit
import FengWangKac.MomentNear
import FengWangKac.MomentTruncationError
import FengWangKac.LocalLandau

/-!
# Moment production controlled by entropy dissipation

The constants in the differential inequality depend only on the
order. The local bounds enter the integrability arguments and the
cutoff errors, which vanish on every fixed time interval.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.MomentGrowth
open WeakTimeMass

def constantTerm (n : ℕ) := ((n:ℝ) + 4) * farCost n
def entropyTerm (n : ℕ) := ((n:ℝ) + 4) * nearFactor n

theorem constantTerm_pos (n : ℕ) : 0 < constantTerm n := by
  have := radius_pos n
  unfold constantTerm farCost
  positivity

theorem entropyTerm_pos (n : ℕ) : 0 < entropyTerm n :=
  mul_pos (by positivity) (nearFactor_pos _)

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {K t : ℝ} {n : ℕ}

theorem action_entropy (h : LocalLandauInputs a u) (ht : 0 < t)
    (hf : Data n K (u t)) (hi : Integrable (fun v => bracket v^(n+4) * u t v))
    (S : Velocity → DiffusionFrame) (hS : ∀ v p, frameQuadratic (S v) p = landauQuadratic (u t) v p) :
    (∫ v, u t v * action (u t) (power (n+4)) S v) ≤
      constantTerm n + entropyTerm n * (∫ v, bracket v^(n+4) * u t v) *
        landauEntropyDissipation (u t) := by
  obtain ⟨l,hl,L,hL,_,_,hg,hg'⟩ := h.profile t ht
  have hd : ContDiff ℝ 1 (u t) := (h.space t ht).of_le (by norm_num)
  obtain ⟨hn,hs,he⟩ := near_identity n hl hL (hg t ht.le le_rfl) hd (hg' t ht le_rfl)
  have hb := hf.split_bound (hd.differentiable le_rfl) (h.pos t ht.le) hi
    (h.entropy_identity t ht).1 hn hs he
  have heq (v : Velocity) : u t v * action (u t) (power (n+4)) S v =
      ((n:ℝ)+4) * ∫ w, weighted (u t) (directed n) (v,w) := by
    rw [hf.action_eq v (hS v),mul_left_comm]
    simp only [weighted,integral_const_mul]
  simp_rw [heq]
  rw [integral_const_mul,← integral_prod _ hf.product_directed]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)+4)).trans_eq ?_
  unfold constantTerm entropyTerm
  ring

end FengWangKac.MomentGrowth
