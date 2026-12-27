import FengWangKac.SharpLowerKernel
import FengWangKac.SharpRosenthalChange

/-! # Reduction of the short-time pair error to compact continuous symmetric kernels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}

theorem Bounds.pair_integrals (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hl : 0 < l) (hL : 0 < L) (hh : PairHardy F J) (hk : SingularTest C K) :
    Integrable (fun V => marginalDensity hn F V * two K V) ∧
    Integrable (fun V : Configuration 2 => tensorDensity f V * two K V) := by
  obtain ⟨W,hw⟩ := majorant hl hL
  have hp := h.rate.pair (by decide : 0 < 2) hn
  exact ⟨hk.integrable hp.nonneg hp.integrable_left (h.marginal_hardy hn hh).1,
    hk.integrable (hp.pos.mono fun _ hv => hv.le) hp.integrable_right
      (hw.comparison h.profile h.cont singular_meas hw.square).1⟩

theorem Control.error_sub (h : Control l L D p M J u) (s : Sample u)
    (hk : SingularTest C K) (hg : Test H₁) :
    s.error K - s.error H₁ = s.error (K - H₁) := by
  obtain ⟨hi,hj⟩ := (h.bounds s).pair_integrals s.size h.window.lower h.window.upper (h.hardy s) hk
  have hp := (h.bounds s).rate.pair (by decide : 0 < 2) s.size
  have hc : Test (two H₁) :=
    hg.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hi' := hc.integrable_mul hp.integrable_left
  have hj' := hc.integrable_mul hp.integrable_right
  have hx {P X Y : Configuration 2 → ℝ} (hi : Integrable (fun V => P V * X V))
      (hj : Integrable (fun V => P V * Y V)) :
      Integrable (fun V => P V * (X V - Y V)) ∧
      (∫ V, P V * (X V - Y V)) = (∫ V, P V * X V) - ∫ V, P V * Y V := by
    simp_rw [mul_sub]
    exact ⟨hi.sub hj,integral_sub hi hj⟩
  unfold Sample.error pairGap
  rw [gap_eq hi hj,gap_eq hi' hj',
    show two (K - H₁) = (fun V => two K V - two H₁ V) from rfl,
    gap_eq (hx hi hi').1 (hx hj hj').1,(hx hi hi').2,(hx hj hj').2]
  ring

theorem Control.remove (h : Control l L D p M J u) (hk : Kernel C K)
    (hb : ∀ H : Velocity × Velocity → ℝ, Test H → (∀ x y, H (x,y) = H (y,x)) →
      Continuous H → HasCompactSupport H → Tendsto (fun s => s.error H) (origin u) (𝓝 0)) :
    Tendsto (fun s => s.error K) (origin u) (𝓝 0) := by
  refine approximation_limit (g' := fun m (s : Sample u) => s.error (truncate K m))
    (fun m => hb _ (hk.truncate_test m) (hk.truncate_symm m) (hk.truncate_cont m)
      (truncate_compact K m)) ?_
  intro ε hε
  obtain ⟨m,hm⟩ := h.small_test hk.truncate_remainder hk.truncate_limit hε
  exact ⟨m,fun s => by rw [h.error_sub s hk.test (hk.truncate_test m)]; exact hm s⟩

end FengWangKac.Sharp.Lower
