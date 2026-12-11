# Type requests at a critical head

Work on Q116 and Q117 began at `2e79e62`. The term, reduction relation and F₁ typing judgment are the ones in the approved problem statement.

## Route

Start with any F₁ typing of the head contractum including all its trailing arguments. Give free term variables the same closed declaration ∀X.X. Under each ordinary lambda, remove the extra assumption when reading a copy of the operand. Under type generalization, close the requested type over the local kinds. Concatenate requests at an application. Record one request per occurrence of the bound variable, including repeated identical types.

At each marked occurrence, reopen its closed request. If one type of the operand serves all requests by lookup, restore the original application at the same outer result. A critical head precludes any such choice. Test whether folding binary upper bounds suffices to join a finite family. Check carefully whether a conflicting pair consists of two original requests or involves an intermediate bound.

## Falsification and review

Give a free binary operator two copies of the identity. Independently type the copies at a symmetric and an asymmetric arrow, then look for a different typing of the unreduced program. Test a copy underneath both kinds of binder, an erased argument, three uses, an open operand and trailing calls. Check these against the exact public declarations and replay the committed source from a clean checkout.
