import CRSpheres

/-!
# 对读文末定理的代数部分

先读下面的“中文主定理”。从冒号读到 `:=` 是命题，从 `:=` 往后是证明。
原稿中的点是 ξ = (z,w)；这里依次用 Re z、Im z、Re w、Im w 四个实坐标。
在项目根目录运行 `lake env lean ReadMain.lean`，可以核验本页的所有命题。
-/

namespace ReadMain

open MvPolynomial CRSpheres
noncomputable section

abbrev «四维实点» := Fin 4 → ℝ
abbrev «四元整系数多项式» := MvPolynomial (Fin 4) ℤ

abbrev «函数值» (S : «四元整系数多项式») (v : «四维实点») : ℝ := aeval v S
abbrev «长度平方» (v : «四维实点») : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

-- hᵀ(D²S)(v)h。pderiv j 是对第 j 个实坐标的形式偏导。
abbrev «Hessian二次型» (S : «四元整系数多项式») (v h : «四维实点») : ℝ :=
  ∑ i, ∑ j, h i * h j * aeval v (pderiv i (pderiv j S))

-- 把同一多项式的整数系数嵌入复数，计算论文定义的 Q，再在实点 v 求值。
abbrev «Q值» (S : «四元整系数多项式») (v : «四维实点») : ℂ :=
  realEval4 v (cartanQ (map (algebraMap ℤ ℂ) S))

theorem «中文主定理» :
    ∃ S : «四元整系数多项式»,
      «函数值» S 0 < 0 ∧
      (∃ p : «四维实点», «函数值» S p = 0) ∧
      (∀ v : «四维实点», «函数值» S v ≤ 0 → «长度平方» v ≤ 1) ∧
      (∀ v h : «四维实点», 2 * «长度平方» h ≤ «Hessian二次型» S v h) ∧
      ∀ v : «四维实点», «函数值» S v = 0 → «Q值» S v ≠ 0 :=
  CRSpheres.exists_integer_strongly_convex_cartan_level

/-!
最前面的“存在 S”管到最后一行，五个条件都用同一个 S。
第三项里的“≤ 0”同时覆盖 S 为负和为零的点；最后一项里的“= 0”只要求在零点检验 Q。
Hessian 那一行对 v 和 h 都没有附加条件，因此下界在整个实四维空间成立。
-/

-- 探查 Q 的定义。把光标放到等式右侧的 cartanRows、definingField 上可跳到源码。
-- j 是行号，k 是列号，^[k.val] 表示把导子迭代 k 次；0 次迭代就是恒等映射。
example (ρ : Poly4) :
    cartanQ ρ = Matrix.det (fun j k : Fin 5 =>
      ((definingField Complex.I ρ)^[k.val]) (cartanRows ρ j)) := rfl

-- 练习：从主定理取出一个真实存在的零点 p，同时证明 Q(S)(p) ≠ 0。
-- 在 Lean 编辑器里把光标放到 have 行的开头，信息窗口会列出 hQ 和 hp。
example : ∃ (S : «四元整系数多项式») (p : «四维实点»), «函数值» S p = 0 ∧ «Q值» S p ≠ 0 := by
  obtain ⟨S, _hOrigin, ⟨p, hp⟩, _hBall, _hHessian, hQ⟩ := «中文主定理»
  have hQp : «Q值» S p ≠ 0 := hQ p hp
  exact ⟨S, p, hp, hQp⟩

end
end ReadMain
